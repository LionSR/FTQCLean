/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Universal.RefRuns
import FTQCLean.FT.Hamiltonian.Universal.RegRecord

/-!
# The decoder of one level for circuits with a register

Lemma 15.7 of the book for one level is extended from circuits without input to circuits `E` with a
register `ι`: there is one isometry from the amplitude vectors of the simulation of `E` to those
of `E` with junk that maps, for every state `φ` of the register, the fault runs of the simulation
of `E` from the encoded state `φ` to combinations of fault runs of `E` from the state `φ` with
faults at the bad locations only (`QHam.exists_regDecoder_sft`).

The decoder is that of the reference circuit of `E` (`QHam.refC`) on the configurations whose
copies hold the codewords of `0`. The logical flips of the copies relate it to the other values
of the copies (`QHam.starDec_embK`), hence to all states of the register.

## Main definitions

* `QHam.encI`: the encoded states of the register.

## Main statements

* `QHam.exists_regDecoder_sft`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67).
-/

open Matrix Finset

namespace QHam

open QCoh QRead CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MInj
  DistillTower

variable {Out : Type}

section Ref

variable {R : Type} [Fintype R] [DecidableEq R] {E : STower.Circuit Out} {ι : R → E.Q}

/-- **The encoded state `φ` of the register** on the register blocks of the simulation of `E`, with
`|0⟩` on all other qubits (with the factor of the unnormalized codeword states). -/
noncomputable def encI (E : STower.Circuit Out) (ι : R → E.Q) (φ : (R → F2) → ℂ) :
    ((sft E).Q → F2) → ℂ :=
  fun y => ∑ x : R → Bool, φ (fun r => F2.ofBool (x r)) * encS E ι x y

/-- The values of the copies as a word on the qubits of the reference circuit. -/
def cpV (E : STower.Circuit Out) (ι : R → E.Q) (x : R → Bool) : Cfg (refC E ι).L (refC E ι).Q :=
  (0, Sum.elim 0 fun r => F2.ofBool (x r))

/-- **The decoder of the reference circuit on the embeddings** for all values of the copies: the
logical flips of the copies move the embedding for `x` to that for `0`. -/
theorem starDec_embK (h : PrepFirstS (Set.range ι) E.prog) {σ : (refC E ι).L → ℕ} {J : Type}
    (D : (Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q → ℂ) →ₗ[ℂ]
      (Cfg (refC E ι).L (refC E ι).Q × J → ℂ))
    (hD : ∀ (q : (refC E ι).Q) (ξ ξ' : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q → ℂ),
      (∀ p, ξ' p ≠ 0 → (trkEnd (refC E ι) σ p).2.est q = 0) →
      (∀ o p, ξ (p.1, p.2 + qubWord (dataQub (refC E ι) σ q) (oddRep o)) = ξ' p) →
      ∀ y j, D ξ' (y, j) = D ξ (y + (0, Pi.single q 1), j))
    (ξ : Cfg (sft E).L (sft E).Q → ℂ) (x : R → Bool) (y) (j : J) :
    D (embK h σ x ξ) (y, j) = D (embK h σ 0 ξ) (y + cpV E ι x, j) := by
  have key : ∀ (S : Finset R) (x : R → Bool) (y), (∀ r, x r = true → r ∈ S) →
      D (embK h σ x ξ) (y, j) = D (embK h σ 0 ξ) (y + cpV E ι x, j) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro x y hx
      have hx0 : x = 0 := funext fun r => by
        by_contra hne
        exact absurd (hx r (Bool.eq_true_of_not_eq_false hne)) (notMem_empty r)
      subst hx0
      have e : cpV E ι 0 = 0 := Prod.ext rfl (funext fun q => by rcases q with q | r <;> rfl)
      rw [e, add_zero]
    | insert r S _ ih =>
      intro x y hx
      by_cases hr : x r = true
      · have h1 := hD (Sum.inr r) (embK h σ (Function.update x r (!x r)) ξ) (embK h σ x ξ)
          (fun p hp => (trkEnd_copy h (of_embK_ne_zero hp).1 r).2)
          (fun o p => embK_flip h σ x r o ξ p) y j
        rw [h1, ih _ _ fun r' hr' => ?_]
        · refine congrArg (fun z => D (embK h σ 0 ξ) (z, j)) ?_
          rw [add_assoc]
          refine congrArg (y + ·) (Prod.ext rfl (funext fun q => ?_))
          rcases q with q | r'
          · rfl
          · change (Pi.single (Sum.inr r) 1 : E.Q ⊕ R → F2) (Sum.inr r') +
              F2.ofBool (Function.update x r (!x r) r') = F2.ofBool (x r')
            by_cases hrr : r' = r
            · subst hrr
              rw [Pi.single_eq_same, Function.update_self, hr]
              rfl
            · rw [Pi.single_eq_of_ne fun e => hrr (Sum.inr_injective e),
                Function.update_of_ne hrr, zero_add]
        · by_cases hrr : r' = r
          · subst hrr
            rw [Function.update_self, hr] at hr'
            exact absurd hr' Bool.false_ne_true
          · rw [Function.update_of_ne hrr] at hr'
            exact mem_of_mem_insert_of_ne (hx r' hr') hrr
      · exact ih x y fun r' hr' => mem_of_mem_insert_of_ne (hx r' hr') fun e => hr (e ▸ hr')
  exact key univ x y fun r _ => mem_univ r

/-- A sum over the values of the copies, as bits and as elements of the field. -/
theorem sum_bits (f : (R → F2) → ℂ) : ∑ x : R → Bool, f (fun r => F2.ofBool (x r)) = ∑ t, f t := by
  refine Fintype.sum_equiv ⟨fun x r => F2.ofBool (x r), fun t r => F2.toBool (t r), fun x => ?_,
    fun t => ?_⟩
    _ _ fun _ => rfl
  · exact funext fun r => F2.toBool_ofBool _
  · exact funext fun r => F2.ofBool_decide _

/-- The fault runs from the encoded states are combinations of those from the codeword states. -/
theorem runF_encI (φ : (R → F2) → ℂ)
    (M : (sft E).L → Bool → Matrix ((sft E).Q → F2) ((sft E).Q → F2) ℂ) :
    runF (cfgOf (encI E ι φ)) (sft E).prog M =
      ∑ x : R → Bool, φ (fun r => F2.ofBool (x r)) • runF (cfgOf (encS E ι x)) (sft E).prog M := by
  funext p
  rw [runF_circuit_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, runF_circuit_apply, encI, mulVec, dotProduct, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_left_comm _ _ _

/-- The configurations of `E` with those of the prefix and of the copies are the configurations of
the reference circuit. -/
def refEquiv (E : STower.Circuit Out) (ι : R → E.Q) (J : Type) :
    Cfg E.L E.Q × ((R × Fin 3 → Bool) × (R → F2) × J) ≃ Cfg (refC E ι).L (refC E ι).Q × J where
  toFun q := ((Sum.elim q.2.1 q.1.1, Sum.elim q.1.2 q.2.2.1), q.2.2.2)
  invFun q := ((fun l => q.1.1 (Sum.inr l), fun x => q.1.2 (Sum.inl x)),
    (fun x => q.1.1 (Sum.inl x), fun r => q.1.2 (Sum.inr r), q.2))
  left_inv _ := rfl
  right_inv q := Prod.ext (Prod.ext (funext fun l => by cases l <;> rfl)
    (funext fun l => by cases l <;> rfl)) rfl

/-- **Lemma 15.7 for one level of a circuit with a register, one decoder for all fault paths and all
states of the register** (Gottesman, p. 312, eqs. (15.63) and (15.67)): if every location of `E`
acts on the register `ι` or on prepared qubits, there is an isometry with junk that maps the fault
runs of the simulation of `E` from the encoded state `φ` to combinations of fault runs of `E` from
the state `φ` of the register, with faults at the bad locations of the fault path only. -/
theorem exists_regDecoder_sft (hι : Function.Injective ι)
    (h : PrepFirstS (Set.range ι) E.prog) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (sft E).L (sft E).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)),
      IsRegDecoder (sft E) E (encI E ι) (inpR ι) (badX E.nodup)
        (fun r => regRec E.prog (decRecS E.prog E.had E.ph E.basis false r)) J Dec := by
  classical
  set σ := seqTime (refC E ι) with hσd
  have hσ : IsSched (refC E ι).prog σ := isSched_seqTime _
  have hσ' : IsSched (refS E ι).prog (sftTime (refC E ι).fixC σ) :=
    isSched_sftTime (refC E ι).fixC σ (isSched_fixC hσ)
  have hS := prepFirstS_refC h
  obtain ⟨J, hJ, D, hin, hsup, hrun, hsh⟩ := exists_starDec (refC E ι) σ hS
    (QLocal.prepFirstH_of_prepFirstS hS) hσ
  obtain ⟨κ, hκ, hκi⟩ := exists_embK_inner h σ
  -- The decoded copies of the embedding for `x` are `x`.
  have hcp : ∀ x ξ q, D (embK h σ x ξ) q ≠ 0 → ∀ r, q.1.2 (Sum.inr r) = F2.ofBool (x r) := by
    intro x ξ q hq r
    obtain ⟨p, hp, -, h2⟩ := hsup _ q hq
    rw [h2]
    exact decQ_copy h hp r
  set a : ℂ := (((√κ)⁻¹ : ℝ) : ℂ) with ha
  let Dec : (Cfg (sft E).L (sft E).Q → ℂ) →ₗ[ℂ]
      (Cfg E.L E.Q × ((R × Fin 3 → Bool) × (R → F2) × J) → ℂ) :=
    { toFun := fun ξ q => a * D (embK h σ 0 ξ) (refEquiv E ι J q)
      map_add' := fun ξ ξ' => funext fun q => by
        rw [map_add, map_add, Pi.add_apply, mul_add]
        rfl
      map_smul' := fun c ξ => funext fun q => by
        rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
        rfl }
  have hDec : ∀ ξ q, Dec ξ q = a * D (embK h σ 0 ξ) (refEquiv E ι J q) := fun _ _ => rfl
  refine ⟨_, inferInstance, Dec, ⟨fun ξ ξ' => ?_, fun p q hq => ?_⟩, fun φ Φ ξ hξ => ?_⟩
  · have h1 : ∀ q, star (Dec ξ q) * Dec ξ' q = star a * a *
        (star (D (embK h σ 0 ξ) (refEquiv E ι J q)) * D (embK h σ 0 ξ') (refEquiv E ι J q)) :=
      fun q => by
        rw [hDec, hDec, star_mul']
        ring
    have h2 : star a * a * (κ : ℂ) = 1 := by
      have hs : star a = a := Complex.conj_ofReal _
      rw [hs, ha, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hκ.le,
        inv_mul_cancel₀ hκ.ne', Complex.ofReal_one]
    simp only [h1, ← mul_sum]
    rw [Equiv.sum_comp (refEquiv E ι J)
      fun q => star (D (embK h σ 0 ξ) q) * D (embK h σ 0 ξ') q, hin, hκi, ← mul_assoc, h2, one_mul]
  · obtain ⟨p', hp', h1, -⟩ := hsup _ _ (right_ne_zero_of_mul hq)
    obtain ⟨h2, -, h3⟩ := of_embK_ne_zero hp'
    have h4 : recut h σ p' = p := by
      by_contra hne
      exact h3 (Pi.single_eq_of_ne hne 1)
    funext l
    have h5 := congrFun h1 (Sum.inr l)
    rw [decR_inr h h2, h4] at h5
    exact (regRec_refC h _ l).symm.trans h5
  · refine mem_slices_of_frames (F := sft E) (E := E) (Dec := Dec) (fun M hM j => ?_) hξ
    obtain ⟨c, x', j⟩ := j
    set ξx : (R → Bool) → Cfg (sft E).L (sft E).Q → ℂ :=
      fun x => runF (cfgOf (encS E ι x)) (sft E).prog M with hξx
    -- The decoded run of the reference circuit.
    set ζ : Cfg (refC E ι).L (refC E ι).Q → ℂ := fun y => ∑ x, D (embK h σ x (ξx x)) (y, j) with hζ
    have hζm : ζ ∈ runSpanC (refC E ι) ((badX E.nodup Φ).image Sum.inr) := by
      have h1 := hrun _ (isWeight_recWt h σ) _ _ (badW_image h σ Φ).subset _
        (gluM_mem_frames (sftTime (refC E ι).fixC σ) (isCTail_refS h) hM) j
      refine (congrArg (· ∈ runSpanC (refC E ι) _) (funext fun y => ?_)).mp h1
      have h2 : (fun p => recWt σ p * runC (ftW (refC E ι) σ).prog
          (gluM (isTail_refC h).eSite (isTail_refC h).eFQ (sftTime (refC E ι).fixC σ) M) p) =
          ∑ x, embK h σ x (ξx x) := funext fun p =>
        (sum_embK hι h hσ' hM p).trans (Finset.sum_apply _ _ _).symm
      refine (congrArg (fun η => D η (y, j)) h2).trans ?_
      rw [map_sum, Finset.sum_apply]
    by_cases hx' : x' = 0
    · have h1 : (fun y => Dec (runF (cfgOf (encI E ι φ)) (sft E).prog M) (y, (c, x', j))) =
          a • regL E ι φ c ζ := by
        funext y
        subst hx'
        set y₀ : (R → F2) → Cfg (refC E ι).L (refC E ι).Q := fun t =>
          (Sum.elim c y.1, Sum.elim y.2 t) with hy₀
        have h2 : ∀ x, D (embK h σ 0 (ξx x)) (y₀ 0, j) = ζ (y₀ fun r => F2.ofBool (x r)) :=
          fun x => by
          have e1 : y₀ (fun r => F2.ofBool (x r)) + cpV E ι x = y₀ 0 := by
            refine Prod.ext (add_zero _) (funext fun q => ?_)
            rcases q with q | r
            · exact add_zero _
            · exact CharTwo.add_self_eq_zero (F2.ofBool (x r))
          rw [← e1, ← starDec_embK h D hsh]
          refine (Fintype.sum_eq_single (f := fun x₂ => D (embK h σ x₂ (ξx x₂))
            (y₀ fun r => F2.ofBool (x r), j)) x fun x₂ hx₂ => ?_).symm
          by_contra hne
          refine hx₂ (funext fun r => ?_)
          have := hcp x₂ _ _ hne r
          rw [← F2.toBool_ofBool (x₂ r), ← this]
          exact F2.toBool_ofBool (x r)
        have h3 : D (embK h σ 0 (runF (cfgOf (encI E ι φ)) (sft E).prog M)) (y₀ 0, j) =
            ∑ x : R → Bool, φ (fun r => F2.ofBool (x r)) * ζ (y₀ fun r => F2.ofBool (x r)) := by
          rw [runF_encI, map_sum, map_sum, Finset.sum_apply]
          refine sum_congr rfl fun x _ => ?_
          rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, h2]
        exact (congrArg (a * ·) (h3.trans (sum_bits fun t => φ t * ζ (y₀ t))))
      rw [h1]
      exact Submodule.smul_mem _ _ (regL_mem hι φ c _ hζm)
    · have h1 : (fun y => Dec (runF (cfgOf (encI E ι φ)) (sft E).prog M) (y, (c, x', j))) = 0 := by
        funext y
        by_contra hne
        refine hx' (funext fun r => ?_)
        exact hcp 0 _ _ (right_ne_zero_of_mul hne) r
      rw [h1]
      exact Submodule.zero_mem _

end Ref

end QHam
