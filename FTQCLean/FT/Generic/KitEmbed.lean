/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitCut
import FTQCLean.FT.Generic.KitDecoded
/-!
# A fault-tolerant kit compiles circuits into levels with fault-tolerant gadgets

The fault-tolerance properties of the gadgets of a kit alone give the properties of the gadgets
inside every realization of the compiled circuit, in the form `HilbertMB.SegLevel.IsFTF` asks.

## Main statements

* `Kit.level_ec`, `Kit.level_gad`: the EC gadgets and the gadgets of the compiled circuit.
* `Kit.level_isFT`: **a fault-tolerant kit compiles every circuit into a level with
  fault-tolerant gadgets**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, 10.10–10.18, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W]
  [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)

variable [Inhabited Lb]
variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (K.nc C + 2))}
  (r : (K.compile C).cm.ViewLocalRealization (K.compile C).blk Eb F')

/-- The EC gadgets of the level compiled from a fault-tolerant kit satisfy the ECRP and ECCP
inside every realization. -/
theorem level_ec {t : ℕ} (hK : K.ECFT t) (e₀ : W → Eb) (k : Layout.ULink C.blk)
    (m : M × (B → Sc)) (p : r.toViewRealization.PIdx (ecList (K.ce C) k)) :
    (nFaults F' (ecList (K.ce C) k) ≤ t →
      ((1 : Matrix (B → Lb') (B → Lb') ℂ) ⊗ₖ BlockCode.place1 (C.layout.lblk k)
          ((K.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList (K.ce C) k)))) *
        dconj K.code (Equiv.refl (B × W)) e₀
          (r.toViewRealization.pOp (ecList (K.ce C) k) m p) =
      dconj K.code (Equiv.refl (B × W)) e₀
        (r.toViewRealization.pOp (ecList (K.ce C) k) m p)) ∧
    ∀ r₀, r₀ + nFaults F' (ecList (K.ce C) k) ≤ t →
      ∃ X : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      dconj K.code (Equiv.refl (B × W)) e₀
          (r.toViewRealization.pOp (ecList (K.ce C) k) m p) *
          ((1 : Matrix (B → Lb') (B → Lb') ℂ) ⊗ₖ BlockCode.place1 (C.layout.lblk k)
            ((K.code.envExt (W → Eb) e₀).filt r₀)) =
        (1 : Matrix (B → Lb') (B → Lb') ℂ) ⊗ₖ X := by
  obtain ⟨F, rs, φ, hF, hloc, hop⟩ := K.exists_alone_ec C r k m
  have hec := hK rs hloc e₀ (m.2 k.val.2) (φ p)
  rw [hF] at hec
  have hd : dconj K.code (Equiv.refl (B × W)) e₀
      (r.toViewRealization.pOp (ecList (K.ce C) k) m p) =
      (BlockCode.place1 k.val.2 ((K.code.envExt (W → Eb) e₀).D *
        rs.pOp (List.finRange (K.ne + 2)) (m.2 k.val.2) (φ p) *
        (K.code.envExt (W → Eb) e₀).Dᴴ)).submatrix
        (BlockCode.pairEquiv B Lb' (Rb × (W → Eb))).symm
        (BlockCode.pairEquiv B Lb' (Rb × (W → Eb))).symm := by
    rw [hop, dconj_place_single K.code _ e₀ _ k.val.2 fun _ => rfl]
  rw [hd, show C.layout.lblk k = k.val.2 from rfl]
  refine ⟨fun hs => ?_, fun r₀ hr₀ => ?_⟩
  · rw [one_kronecker_place1, place1_submatrix_mul, hec.ecrp hs]
  · obtain ⟨X, hX⟩ := hec.eccp r₀ hr₀
    refine ⟨BlockCode.place1 k.val.2 X, ?_⟩
    rw [one_kronecker_place1, place1_submatrix_mul, hX, one_kronecker_place1]

open scoped Classical in
/-- The gadgets of the level compiled from a fault-tolerant kit act as ideal locations on
filtered inputs inside every realization. -/
theorem level_gad {t : ℕ} (hK : ∀ σ p, K.GadFTAt t σ p) (e₀ : W → Eb) (j : Fin (n + 2))
    (m : M × (B → Sc)) (ρ : B → ℕ)
    (hρ : ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j) ≤ t) :
    ChanIdeal C.cm C.layout j m.1 ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j) ρ)
      ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j)
        fun _ => ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j))
      (fun p => dconj K.code (Equiv.refl (B × W)) e₀
        (r.toViewRealization.pOp (gadList (K.ce C) j) m p))
      (fun p => r.toViewRealization.pOut (gadList (K.ce C) j) m p) (K.dlab C j) := by
  obtain ⟨F, rs, φ, ψ, hF, hloc, hop, hout, hfin⟩ := K.exists_alone_gad C r j m
  have hsum : ∑ b ∈ C.layout.blk j, ρ b = ∑ c, ρ (C.prog.pos j c) := Finset.sum_map _ _ _
  have hρ' : ∑ c, ρ (C.prog.pos j c) + #F ≤ t := by
    rw [hF, ← hsum]
    exact hρ
  obtain ⟨hfilt, Ik, hIk, hIk', Kk, outc, kbr, ⟨Ak, hAk, hAs⟩, hKf, hKnone, hKvis, hKsum⟩ :=
    hK (C.prog.sh j) (C.prog.sel j m.1) rs hloc (fun c => m.2 (C.prog.pos j c))
      (fun c => ρ (C.prog.pos j c)) hρ'
  have hG : ∀ q, dconj K.code (Equiv.refl (B × W)) e₀
      (r.toViewRealization.pOp (gadList (K.ce C) j) m q) =
      dlift (C.prog.pos j) (K.gdec (rs.pOp (List.finRange (K.ng (C.prog.sh j) + 2))
        (fun c => m.2 (C.prog.pos j c)) (φ q))) := fun q => by
    rw [hop q, dconj_place_gad]
  have hFi : (1 : Matrix (B → Lb') (B → Lb') ℂ) ⊗ₖ
      (K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j) ρ =
      dlift (C.prog.pos j) ((1 : Matrix (Fin (A'.ar (C.prog.sh j)) → Lb') _ ℂ) ⊗ₖ
        (K.code.gFilt univ (fun c => ρ (C.prog.pos j c)) ⊗ₖ
          (1 : Matrix (Fin (A'.ar (C.prog.sh j)) × W → Eb) _ ℂ))) :=
    (dlift_one_kronecker_gFilt K e₀ (C.prog.pos j) ρ).symm
  have hFo : (1 : Matrix (B → Lb') (B → Lb') ℂ) ⊗ₖ
      (K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j)
        (fun _ => ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j)) =
      dlift (C.prog.pos j) ((1 : Matrix (Fin (A'.ar (C.prog.sh j)) → Lb') _ ℂ) ⊗ₖ
        (K.code.gFilt univ (fun _ => ∑ c, ρ (C.prog.pos j c) + #F) ⊗ₖ
          (1 : Matrix (Fin (A'.ar (C.prog.sh j)) × W → Eb) _ ℂ))) := by
    rw [← hF, hsum]
    exact (dlift_one_kronecker_gFilt K e₀ (C.prog.pos j) _).symm
  have hP : ((1 : Matrix (Fin (A'.ar (C.prog.sh j)) → Lb') _ ℂ) ⊗ₖ
      (K.code.gFilt univ (fun c => ρ (C.prog.pos j c)) ⊗ₖ
        (1 : Matrix (Fin (A'.ar (C.prog.sh j)) × W → Eb) _ ℂ))).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_one, (K.code.gFilt_isHermitian _ _).eq]
  refine ⟨fun q => ?_, Ik, hIk, hIk', fun k => dlift (C.prog.pos j) (Kk k), outc,
    fun k => (kbr k).map ψ.symm, ⟨fun k => lift (C.prog.pos j)
      ((Ak k).submatrix (regS _ W Rb Eb) (regS _ W Rb Eb)), fun k => ?_, fun o => ?_⟩,
    fun k => ?_, fun k => ?_, fun k hk => ?_, fun k x' hk d₂ _ => ?_, fun x' σ' h1 h2 => ?_⟩
  · dsimp only
    rw [hG, hFi, hFo, ← klift_mul, ← klift_mul, hfilt]
  · have hA := hAk k
    dsimp only at hA ⊢
    rw [hA, dlift_kronecker]
    rfl
  · dsimp only
    rw [sum_lift_conjTranspose_mul]
    erw [hAs o]
    rw [submatrix_one_equiv, lift_one]
  · have hA := hAk k
    dsimp only at hA ⊢
    rw [hA, dlift_kronecker]
    exact isBlockLocal_kronecker (isSupportedOn_lift _ _) (isSupportedOn_lift _ _)
  · rw [hFi, hFo, ← klift_mul, ← klift_mul, hKf k]
  · rw [hFi, ← klift_mul, hKnone k (Option.map_eq_none_iff.1 hk), klift_zero]
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hk
    have hv : A'.vis (C.prog.sh j) (outc k) = A'.vis (C.prog.sh j) (K.dlab C j (ψ.symm a)) := by
      rw [hKvis k a ha, ← hfin, Equiv.apply_symm_apply]
    change C.prog.upd j d₂ (A'.vis _ (outc k)) =
      C.prog.upd j d₂ (A'.vis _ (K.dlab C j (ψ.symm a)))
    rw [hv]
  · have hL : (univ.filter fun k => (kbr k).map ψ.symm = some x') =
        univ.filter fun k => kbr k = some (ψ x') := by
      refine Finset.filter_congr fun k _ => ?_
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [ha, Equiv.apply_symm_apply]
      · exact fun h => ⟨ψ x', h, ψ.symm_apply_apply x'⟩
    have hR : ∑ i ∈ univ.filter fun i => r.toViewRealization.pOut (gadList (K.ce C) j) m i = x',
        dconj K.code (Equiv.refl (B × W)) e₀ (r.toViewRealization.pOp (gadList (K.ce C) j) m i) *
          σ' * (dconj K.code (Equiv.refl (B × W)) e₀
            (r.toViewRealization.pOp (gadList (K.ce C) j) m i))ᴴ =
        ∑ i ∈ univ.filter fun i =>
            rs.pOut (List.finRange (K.ng (C.prog.sh j) + 2)) (fun c => m.2 (C.prog.pos j c)) i =
              ψ x',
          dlift (C.prog.pos j) (K.gdec (rs.pOp (List.finRange (K.ng (C.prog.sh j) + 2))
            (fun c => m.2 (C.prog.pos j c)) i)) * σ' *
          (dlift (C.prog.pos j) (K.gdec (rs.pOp (List.finRange (K.ng (C.prog.sh j) + 2))
            (fun c => m.2 (C.prog.pos j c)) i)))ᴴ := by
      refine Finset.sum_equiv φ (fun i => ?_) fun i _ => by rw [hG]
      simp only [mem_filter, mem_univ, true_and, hout, ψ.apply_eq_iff_eq]
    rw [hFi] at h1
    simp only [hL]
    rw [hR, sum_klift_conj, sum_klift_conj,
      sum_conj_kron_one hP _ _ (hKsum (ψ x')) (klift_mul_eq h1) (h2.submatrix _)]

variable [DecidableEq Out]

/-- **A fault-tolerant kit compiles every circuit into a level with fault-tolerant gadgets**
(Gottesman, Definitions 10.5, 10.6): the gadget properties of Definitions 10.10–10.18 for the
gadgets alone give them inside every realization of the compiled circuit. -/
theorem level_isFT {t : ℕ} (hK : K.IsFT t) : (K.level C).IsFT t where
  ec r e₀ k m p := K.level_ec C r hK.ec e₀ k m p
  gad r e₀ j m ρ _ hρ := K.level_gad C r hK.gad e₀ j m ρ hρ

end Kit

end HilbertMB
