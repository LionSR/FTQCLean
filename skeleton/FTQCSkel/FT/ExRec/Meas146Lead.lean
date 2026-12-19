/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Meas146Base
/-!
# Level reduction with measurement gadgets: the filters before a good location

The decoded state before a location that Procedure 14.1 leaves good passes the filters of its
leading EC gadgets. This uses the ECRP of the EC gadgets only (`SegLevel.IsECFT`), not the
properties of the gate, preparation and measurement gadgets, so it holds for the levels with
measurement gadgets of `SegLevel.IsFTM`.

## Main statements

* `SegLevel.rectOp_filt_of_link_ec`: the ECRP in the rectangle of the producer of a link.
* `SegLevel.decRect_state_filt_ec`: the decoded state before a good location passes the
  filters of its leading EC gadgets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.7, 10.17, 14.2–14.4, Procedure 14.1, Theorem 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace SegLevel

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
  (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) {t : ℕ}

omit [Fintype Out] [Fintype M] [Fintype M'] [DecidableEq M'] in
/-- **The ECRP in the rectangle of the producer of a link** (Gottesman, Definition 10.17), from
the properties of the EC gadgets alone: if the EC gadget of the link `k` stays with its producer
and has at most `t` faults, every Kraus operator of the decoded rectangle of the producer
outputs states passing, on the block of `k`, the filter of the number of faults of this EC
gadget. -/
theorem rectOp_filt_of_link_ec (hec : H.IsECFT t) (Bd : Finset (Fin (n + 2))) (k : Lk)
    (hk : Λ.W.cons k ∉ Bd) (hs : nFaults F' (ecList H.e k) ≤ t) (d : M)
    (q : M × r.toViewRealization.PIdx (rectList H.e Λ Bd (Λ.W.prod k))) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
        ((H.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList H.e k)))) *
      H.rectOp r e₀ Bd (Λ.W.prod k) d q = H.rectOp r e₀ Bd (Λ.W.prod k) d q := by
  unfold rectOp
  split_ifs
  swap
  · exact Matrix.mul_zero _
  obtain ⟨K₁, K₂, hkept, -, hK₂⟩ := exists_filter_eq_append (l := List.finRange (n' + 2))
    (p := fun x => decide (∃ k', IsEC H.e x k' ∧ Λ.W.prod k' = Λ.W.prod k ∧ Λ.W.cons k' ∉ Bd))
    (q := fun x => decide (IsEC H.e x k)) (List.sortedLT_finRange _).pairwise
    (fun x _ hx => decide_eq_true ⟨k, of_decide_eq_true hx, rfl, hk⟩)
    (fun x _ y _ z _ hx hy hz hxy hyz => by
      obtain ⟨k', hk', hp, -⟩ := of_decide_eq_true hy
      obtain rfl := H.ec_sep x y z k k' (of_decide_eq_true hx) hk' (of_decide_eq_true hz) hp.symm
        hxy hyz
      exact decide_eq_true hk')
  have hkept' : keptList H.e Λ Bd (Λ.W.prod k) = K₁ ++ ecList H.e k ++ K₂ := hkept
  have hoff : ∀ y ∈ K₂, Λ.lblk k ∉ H.fb y := fun y hy => by
    obtain ⟨hpy, hqy, x, -, hqx, hxy⟩ := hK₂ y hy
    obtain ⟨k', hk', hp, -⟩ := of_decide_eq_true hpy
    exact H.ec_last x y k (of_decide_eq_true hqx) hxy ((hk'.segOf_eq Λ).trans hp)
      fun h => by simp [h] at hqy
  have key : ∀ l : List (Fin (n' + 2)), l = movedList H.e Λ Bd (Λ.W.prod k) ++
      gadList H.e (Λ.W.prod k) ++ K₁ ++ ecList H.e k ++ K₂ → ∀ m p,
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
          ((H.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList H.e k)))) *
        dconj H.code H.eb e₀ (r.toViewRealization.pOp l m p) =
      dconj H.code H.eb e₀ (r.toViewRealization.pOp l m p) := by
    rintro l rfl m p
    obtain ⟨m₂, p₁, p₂, h₁⟩ := r.toViewRealization.exists_pOp_append _ _ m p
    obtain ⟨m₁, p₃, p₄, h₂⟩ := r.toViewRealization.exists_pOp_append _ _ m p₁
    rw [h₁, h₂, dconj_mul, dconj_mul, ← Matrix.mul_assoc,
      H.commute_dconj_pOp r e₀ _ K₂ hoff, Matrix.mul_assoc, ← Matrix.mul_assoc _ (dconj _ _ _ _),
      (hec r e₀ k m₁ p₄).1 hs]
  exact key _ (by rw [rectList, hkept']; simp only [List.append_assoc]) _ _

omit [Fintype Out] [Fintype M'] [DecidableEq M'] in
/-- **The decoded state before a good location passes the filters of its leading EC gadgets**
(Gottesman, Definitions 10.7, 10.17, in the proof of Theorem 14.1), from the properties of the
EC gadgets alone. -/
theorem decRect_state_filt_ec (hec : H.IsECFT t) {j : Fin (n + 2)} (hj : j ∉ H.bad t F')
    (d : M) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) (H.leadRho F' j)) *
      (H.decRect r e₀ (H.bad t F')).state (C.inState ⊗ₖ H.env0 r) j.val d =
      (H.decRect r e₀ (H.bad t F')).state (C.inState ⊗ₖ H.env0 r) j.val d := by
  let w : CMCircuit.DecWitness C Λ.blk fun o => ∑ m, ∑ x with C.read m x = o, ∑ s,
      ((H.decRect r e₀ (H.bad t F')).state (C.inState ⊗ₖ H.env0 r) (n + 2) m (x, s)
        (x, s)).re :=
    { S := Rb × (W → Eb)
      R := H.decRect r e₀ (H.bad t F')
      env0 := H.env0 r
      env0_psd := H.env0_psd r
      env0_trace := H.env0_trace r
      out_eq := fun _ => rfl }
  refine w.mul_state_of_lead (H.code.envExt (W → Eb) e₀) j (H.leadRho F' j) (fun b hb => ?_) d
  have hsum := H.nFaults_exRec_le hj
  have hle : H.leadRho F' j b ≤ t :=
    (single_le_sum (fun _ _ => Nat.zero_le _) hb).trans (by omega)
  rcases H.fed j b hb with ⟨k, hk, rfl⟩ | hfr
  · subst hk
    have hρ : H.leadRho F' (Λ.W.cons k) (Λ.lblk k) = nFaults F' (ecList H.e k) := by
      rw [leadRho, Finset.sum_eq_single_of_mem k (mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩)]
      intro k' hk' hne
      obtain ⟨h1, h2⟩ := (mem_filter.mp hk').2
      exact absurd h2 (Λ.lblk_ne_of_live (Λ.live_of_cons_eq h1) (Λ.live_of_cons_eq rfl) hne)
    refine Or.inr ⟨Λ.W.prod k, Λ.prod_lt_cons k, fun j₁ h1 h2 => Λ.lblk_between k j₁ h1 h2,
      fun m p => ?_⟩
    rw [hρ]
    exact H.rectOp_filt_of_link_ec r e₀ hec (H.bad t F') k hj (hρ ▸ hle) m p
  · refine Or.inl ⟨fun j₀ h => hfr j₀ h, ?_⟩
    have hρ : H.leadRho F' j b = 0 := by
      refine sum_eq_zero fun k hk => absurd hfr ?_
      obtain ⟨h1, rfl⟩ := (mem_filter.mp hk).2
      exact Λ.not_fresh_lblk h1
    rw [hρ, ← mul_kronecker_mul, Matrix.one_mul, H.place1_filt_mul_env0 r e₀ b]

end SegLevel

end HilbertMB
