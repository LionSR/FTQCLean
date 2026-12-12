/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotTeleportIdeal
import FTQCLean.FT.HGPSingleShotTeleportLaw
import FTQCLean.FT.Schema.LogicalCSSLaw
import FTQCLean.Stabilizer.InterleavedConcatenation

/-!
# Chains of teleported logical CSS gates: the ideal law is the logical law

`FTQCLean/FT/HGPSingleShotTeleportLaw.lean` bounds the total variation between the law of the
corrected final outcomes of a chain of teleported logical CSS gates and the ideal law, the law of
the corrected outcomes of the ideal tape alone. This file identifies the ideal law with the outcome
law of the logical circuit (Gottesman `arXiv:1310.2984v3`, Theorem 1: the output distribution of
the fault-tolerant simulation is close to that of the ideal circuit).

The ideal tape consists of the initial points `π0` of the blocks (zero syndrome) and the two halves
`(u₁ k, u₂ k)` of the ancilla pairs, related by the frame correction of the gate. Its Bell records
are `TeleChain.idealRec` and its final records `TeleChain.idealRun`. By
`TeleChain.frameRun_ideal_mem_zero` the randomness of the Bell pairs cancels, and the corrected
read-out of a final block is the logical run `TeleChain.logicalRun` of the read-outs of the
initial points, step `j` applying the logical action `M j` of its gate to its data block and
writing the result on its output block, and then its link `(c, t)`, if any, adding the value of
block `c` to that of block `t` (`SingleShotCSS.rd_ideal_eq_logicalRun`). For this the read-out
sees only the `X` parts (`hrdX`), on which the transversal CNOT of a link acts as the logical CNOT
from block `c` to block `t` (`TeleChain.rd_linkSymp`; Gottesman `arXiv:1310.2984v3`, Section 6,
lines 439–443). When the joint
read-outs of the initial points of all blocks are uniform on a logical subspace `W` of
`Fin B → O`, the ideal law is the law of the logical run of a uniform point
(`SingleShotCSS.idealLaw_eq_logical`), and on blocks alive at the end this is the Born law of the
logical circuit acting on the logical CSS state `|W⟩`, measured on those blocks
(`SingleShotBlocks.TeleChain.logicalLaw_eq_born`). The subspace `W` need not be a product over
the blocks: an encoded Bell pair on two blocks gives the diagonal. The logical circuit is the
unitary `TeleChain.logicalCirc`: step `j` exchanges the contents of its data block and its output
block, applying `M j` on the way to the output (`TeleChain.swapStep`), and then applies the CNOT
of its link (`TeleChain.linkStep`); on alive blocks (`TeleChain.liveRun`: the target of a link
stays alive when both of its blocks are) it agrees with the logical run
(`TeleChain.logicalRun_eq_logicalCirc`).

Combined with `SingleShotCSS.TeleCSSBound.tvDist_le` this gives the bound in total variation
between the protocol's corrected outcomes and the Born law of the logical circuit
(`SingleShotCSS.TeleCSSBound.tvDist_born_le`).

The logical actions of the identity and of the logical controlled-NOT within one block are
computed for read-outs of the `X` part (`SingleShotCSS.rd_frame_identity`,
`SingleShotCSS.rd_frame_logicalCnot`); for the read-out of the logical `Z` operators of a logical
basis the logical controlled-NOT acts as the controlled-NOT `o ↦ o + o c • e t` of the logical
bits (`SingleShotCSS.zReadout_frame_logicalCnot`).

## Main definitions

* `SingleShotBlocks.TeleChain.logicalRun`, `SingleShotBlocks.TeleChain.liveRun`.
* `SingleShotBlocks.TeleChain.swapStep`, `SingleShotBlocks.TeleChain.logicalCirc`.
* `SingleShotCSS.cnotLin`, `SingleShotCSS.cnotEquiv`, `SingleShotCSS.zReadout`.

## Main statements

* `SingleShotBlocks.TeleChain.logicalRun_eq_logicalCirc`,
  `SingleShotBlocks.TeleChain.logicalLaw_eq_born`.
* `SingleShotCSS.rd_ideal_eq_logicalRun`, `SingleShotCSS.idealLaw_eq_logical`.
* `SingleShotCSS.TeleCSSBound.tvDist_born_le`.

The statements before the last one are exact, with every hypothesis explicit. The restrictions
of the comparison with the logical circuit (the ideal tape, one read-out basis, alive blocks) are
recorded once, in the scope restriction of
`SingleShotCSS.TeleCSSBound.tvDist_born_le`.
-/

open Finset Matrix ConstantOverheadCircuit

namespace SingleShotBlocks.TeleChain

variable {B T Nt : ℕ} (C : TeleChain B T Nt)

section Logical

variable {O : Type*} [AddCommGroup O] [Module F2 O]

/-- **The logical run of a chain**: block `i` starts with the logical value `x0 i`, step `j`
writes `M j` of the value of its data block on its output block, and clears its data block and
its first ancilla block; the link of step `j` from `c` to `t` adds the value of `c` to `t` (the
logical transversal CNOT on read-outs of the `X` part). -/
def logicalRun (M : Fin Nt → O →ₗ[F2] O) (x0 : Fin B → O) : ℕ → Fin B → O :=
  C.blockRun (linkAdd false) x0 fun j x => M j (x (C.gate j).data)

/-- The action of a link on the alive blocks: the target stays alive when the control is. -/
def linkLive (e : Fin B × Fin B) (F : Fin B → F2) : Fin B → F2 :=
  fun i => if i = e.2 then F i * F e.1 else F i

/-- **The alive blocks**: every block is alive at the start, step `j` makes its output block
alive exactly when its data block is, and kills its data block and its first ancilla block; the
target of a link stays alive when its control is. A block is alive when `liveRun` is `1`. -/
def liveRun : ℕ → Fin B → F2 :=
  C.blockRun linkLive (fun _ => 1) fun j x => x (C.gate j).data

/-- **One step of the logical circuit**: the contents of the data block and of the output block
are exchanged, with `M` applied on the way to the output block and `M⁻¹` on the way back. -/
def swapStepLin (Me : O ≃ₗ[F2] O) (g : TeleGate B) : (Fin B → O) →ₗ[F2] (Fin B → O) where
  toFun x i := if i = g.anc₂ then Me (x g.data) else if i = g.data then Me.symm (x g.anc₂) else x i
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem swapStepLin_involutive (Me : O ≃ₗ[F2] O) (g : TeleGate B) :
    Function.Involutive (swapStepLin Me g) := by
  intro x
  funext i
  simp only [swapStepLin, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> simp_all [g.data_ne_anc₂]

/-- **One step of the logical circuit**, as an invertible linear map (an involution). -/
def swapStep (Me : O ≃ₗ[F2] O) (g : TeleGate B) : (Fin B → O) ≃ₗ[F2] (Fin B → O) :=
  LinearEquiv.ofInvolutive (swapStepLin Me g) (swapStepLin_involutive Me g)

theorem swapStep_apply (Me : O ≃ₗ[F2] O) (g : TeleGate B) (x : Fin B → O) (i : Fin B) :
    swapStep Me g x i =
      if i = g.anc₂ then Me (x g.data) else if i = g.data then Me.symm (x g.anc₂) else x i :=
  rfl

/-- **The logical transversal CNOT** from block `e.1` to block `e.2`: `x ↦ x + x_{e.1}` on block
`e.2`. -/
def linkLin (e : Fin B × Fin B) : (Fin B → O) →ₗ[F2] (Fin B → O) where
  toFun := linkAdd false e
  map_add' := linkAdd_add false e
  map_smul' c x := by
    funext i
    simp only [linkAdd, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [smul_add]

theorem linkLin_involutive {e : Fin B × Fin B} (h : e.1 ≠ e.2) :
    Function.Involutive (linkLin (O := O) e) := by
  intro x
  funext i
  simp only [linkLin, LinearMap.coe_mk, AddHom.coe_mk, linkAdd, linkPair, Bool.false_eq_true,
    ↓reduceIte, h]
  split_ifs
  · rw [add_assoc, ← two_smul F2 (x e.1), show (2 : F2) = 0 from rfl, zero_smul, add_zero]
  · rfl

/-- **The logical link of step `k`**: the logical transversal CNOT of its link, or the
identity. -/
def linkStep (k : Fin Nt) : (Fin B → O) ≃ₗ[F2] (Fin B → O) :=
  match h : C.link k with
  | none => LinearEquiv.refl F2 _
  | some e => LinearEquiv.ofInvolutive (linkLin e) (linkLin_involutive (C.link_ne k e h))

theorem linkStep_apply (k : Fin Nt) (x : Fin B → O) :
    C.linkStep k x = C.linkApply (linkAdd false) k x := by
  unfold linkStep
  split
  · next h => rw [C.linkApply_of_none _ h]; rfl
  · next e h => rw [C.linkApply_of_some _ h]; rfl

/-- The step of the logical circuit before round `n`: `swapStep` of gate `n` followed by the
logical link of step `n`, or the identity after the last gate. -/
def circStep (Me : Fin Nt → O ≃ₗ[F2] O) (n : ℕ) : (Fin B → O) ≃ₗ[F2] (Fin B → O) :=
  if h : n < Nt then (swapStep (Me ⟨n, h⟩) (C.gate ⟨n, h⟩)).trans (C.linkStep ⟨n, h⟩)
  else LinearEquiv.refl F2 _

/-- **The logical circuit of a chain**, a permutation of the logical computational basis of the
`B` blocks: the product of its first `n` steps `circStep`. -/
def logicalCirc (Me : Fin Nt → O ≃ₗ[F2] O) : ℕ → (Fin B → O) ≃ₗ[F2] (Fin B → O)
  | 0 => LinearEquiv.refl F2 _
  | n + 1 => (logicalCirc Me n).trans (C.circStep Me n)

private theorem f2_mul_eq_one {a b : F2} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  revert a b
  decide

omit [Module F2 O] in
/-- A link agrees on two carried logical values on the blocks alive after it, when they agree on
the blocks alive before it. -/
theorem linkApply_eq_of_live (k : Fin Nt) (Wl : Fin B → F2) (Wv S : Fin B → O)
    (h : ∀ j, Wl j = 1 → Wv j = S j) (i : Fin B) (hi : C.linkApply linkLive k Wl i = 1) :
    C.linkApply (linkAdd false) k Wv i = C.linkApply (linkAdd false) k S i := by
  rcases hl : C.link k with _ | e
  · rw [C.linkApply_of_none _ hl] at hi
    rw [C.linkApply_of_none _ hl, C.linkApply_of_none _ hl]
    exact h i hi
  · rw [C.linkApply_of_some _ hl] at hi
    rw [C.linkApply_of_some _ hl, C.linkApply_of_some _ hl]
    simp only [linkAdd, linkLive, linkPair, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    split_ifs at hi ⊢
    · obtain ⟨h1, h2⟩ := f2_mul_eq_one hi
      rw [h i h1, h e.1 h2]
    · exact h i hi

/-- **On alive blocks the logical run is the logical circuit**: for invertible logical actions
`Me j`, the value of an alive block in the logical run is its value under the logical circuit. -/
theorem logicalRun_eq_logicalCirc (Me : Fin Nt → O ≃ₗ[F2] O) (x0 : Fin B → O) :
    ∀ n i, C.liveRun n i = 1 →
      C.logicalRun (fun j => (Me j).toLinearMap) x0 n i = C.logicalCirc Me n x0 i := by
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i hi
    by_cases hn : n < Nt
    · simp only [logicalRun, liveRun] at ih hi ⊢
      rw [blockRun_succ _ _ _ _ hn] at hi
      rw [blockRun_succ _ _ _ _ hn, logicalCirc, LinearEquiv.trans_apply]
      simp only [circStep, hn, ↓reduceDIte, LinearEquiv.trans_apply, linkStep_apply]
      refine C.linkApply_eq_of_live _ _ _ _ (fun j hj => ?_) i hi
      rw [swapStep_apply]
      by_cases h2 : j = (C.gate ⟨n, hn⟩).anc₂
      · simp only [h2, ↓reduceIte] at hj ⊢
        rw [LinearEquiv.coe_coe, ih _ hj]
      · simp only [h2, ↓reduceIte] at hj ⊢
        by_cases h01 : j = (C.gate ⟨n, hn⟩).data ∨ j = (C.gate ⟨n, hn⟩).anc₁
        · simp only [h01, ↓reduceIte] at hj
          exact absurd hj (by decide)
        · have hd : ¬j = (C.gate ⟨n, hn⟩).data := fun h => h01 (Or.inl h)
          have ha : ¬j = (C.gate ⟨n, hn⟩).anc₁ := fun h => h01 (Or.inr h)
          simp only [hd, ha, or_self, ↓reduceIte] at hj ⊢
          exact ih j hj
    · simp only [logicalRun, liveRun, blockRun, hn, dite_false] at ih hi ⊢
      rw [logicalCirc, LinearEquiv.trans_apply]
      simp only [circStep, hn, ↓reduceDIte, LinearEquiv.refl_apply]
      exact ih i hi

/-- **The law of the logical run on alive blocks is the Born law of the logical circuit**: if the
initial logical values of the blocks are uniform on a subspace `W` of `Fin B → O` and every block
read in `fin` is alive at the end, the law of the final values of the logical run on `fin` is the
marginal on `fin` of the Born law of the logical circuit `logicalCirc Me Nt` applied to the
logical CSS state `cssVec W`. For a product `W = Submodule.pi univ Wlog` this state is the tensor
product of the logical CSS states `|Wlog i⟩` (`LogicalCSS.cssVec_pi`). -/
theorem logicalLaw_eq_born [Fintype O] [DecidableEq O] (Me : Fin Nt → O ≃ₗ[F2] O)
    (W : Submodule F2 (Fin B → O)) (fin : Finset (Fin (T + 1) × Fin B))
    (hlive : ∀ m ∈ fin, C.liveRun Nt m.2 = 1) :
    ComposableFT.pushforward
        (fun x0 => fun m : fin => C.logicalRun (fun j => (Me j).toLinearMap) x0 Nt m.1.2)
        (LogicalCSS.unifOn W) =
      ComposableFT.pushforward (fun y : Fin B → O => fun m : fin => y m.1.2)
        fun y => ‖LogicalCSS.permVec (C.logicalCirc Me Nt) (LogicalCSS.cssVec W) y‖ ^ 2 := by
  rw [LogicalCSS.born_permVec_cssVec, ← LogicalCSS.pushforward_unifOn,
    ← ComposableFT.pushforward_comp]
  congr 1
  funext x0 m
  exact C.logicalRun_eq_logicalCirc Me x0 Nt m.1.2 (hlive _ m.2)

/-- **A read-out of the `X` part sees the link as the logical transversal CNOT**: if `rd`
vanishes on the Pauli points with zero `X` part, then `rd` of the link applied to Pauli points is
the link `linkAdd false` applied to their read-outs. -/
theorem rd_linkSymp {Q : Type*} (rd : Symp Q F2 →ₗ[F2] O) (hrdX : ∀ v, Symp.x v = 0 → rd v = 0)
    (e : Fin B × Fin B) (F : Fin B → Symp Q F2) (i : Fin B) :
    rd (linkSymp e F i) = linkAdd false e (fun j => rd (F j)) i := by
  have key : ∀ v w : Symp Q F2, Symp.x v = Symp.x w → rd v = rd w := fun v w h => by
    rw [← sub_eq_zero, ← map_sub]
    exact hrdX _ (by rw [map_sub, h, sub_self])
  simp only [linkAdd, linkPair, Bool.false_eq_true, ↓reduceIte]
  split_ifs with h
  · rw [← map_add]
    refine key _ _ (funext fun q => ?_)
    simp [linkSymp, linkAdd, linkPair, h]
  · refine key _ _ (funext fun q => ?_)
    simp [linkSymp, linkAdd, linkPair, h]

end Logical

end SingleShotBlocks.TeleChain

namespace SingleShotCSS

open Relation SingleShot SingleShotPerc SingleShotCirc SingleShotBlocks HGPSSF CircuitMemory
  ConstantOverheadJointNoise SmallSetFlip FTQCLean FTQCLean.Tower ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
variable {S T B Nt : ℕ}

section Ideal

variable {O : Type*} [AddCommGroup O] [Module F2 O]

/-- The links preserve the points of zero syndrome. -/
theorem hgpSympCheck_linkSymp {H : Matrix κ ι F2} (e : Fin B × Fin B)
    (F : Fin B → Symp (Qb κ ι) F2) (hF : ∀ j, hgpSympCheck H *ᵥ F j = 0) (i : Fin B) :
    hgpSympCheck H *ᵥ TeleChain.linkSymp e F i = 0 := by
  have hx := TeleChain.linkAdd_inv (fun x => hgpHX H H *ᵥ x = 0)
    (fun a b ha hb => by rw [mulVec_add, ha, hb, add_zero]) false e (fun j => F j ∘ Sum.inl)
    (fun j => hgpHX_mulVec_x_of_hgpSympCheck (hF j)) i
  have hz := TeleChain.linkAdd_inv (fun x => hgpHZ H H *ᵥ x = 0)
    (fun a b ha hb => by rw [mulVec_add, ha, hb, add_zero]) true e (fun j => F j ∘ Sum.inr)
    (fun j => hgpHZ_mulVec_z_of_hgpSympCheck (hF j)) i
  rw [sumCheck_mulVec, TeleChain.linkSymp_inl, TeleChain.linkSymp_inr, hx, hz,
    Sum.elim_zero_zero]

/-- **The corrected read-out of the noiseless run is the logical run** (Gottesman
`arXiv:1310.2984v3`, Sections 5–6, state-level reading of teleportation). Let `rd` be a read-out
vanishing on the stabilizers and let the logical action `M j` of gate `j` describe `rd` after the
frame correction on vectors of zero syndrome (`hM`). If the initial points have zero syndrome and
each ancilla pair satisfies the pair relation of the frame correction, then the read-out of the
point of every block plus the Pauli frame kept from the noiseless records is the logical run of
the read-outs of the initial points. -/
theorem rd_ideal_eq_logicalRun {H : Matrix κ ι F2} (C : TeleChain B T Nt)
    (G : Fin Nt → HGPCSSGate H) (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (hrd : ∀ s ∈ hgpSympStab H, rd s = 0) (hrdX : ∀ v, Symp.x v = 0 → rd v = 0)
    (M : Fin Nt → O →ₗ[F2] O)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rd ((G j).frame v) = M j (rd v))
    (π0 : Fin B → Symp (Qb κ ι) F2) (hπ0 : ∀ i, hgpSympCheck H *ᵥ π0 i = 0)
    (u₁ u₂ : Fin Nt → Symp (Qb κ ι) F2)
    (hpair : ∀ j, (G j).frame (u₁ j) + u₂ j ∈ hgpSympStab H) (i : Fin B) :
    rd (C.idealRun TeleChain.linkSymp π0 u₂ Nt i +
        C.frameRun TeleChain.linkSymp (fun j => (G j).frame) 0
          (C.idealRec TeleChain.linkSymp π0 u₁ u₂) Nt i) =
      C.logicalRun M (fun i => rd (π0 i)) Nt i := by
  have hmem := C.frameRun_ideal_mem_zero TeleChain.linkSymp (hgpSympStab H)
    TeleChain.linkSymp_add (TeleChain.linkSymp_mem_sumStab _ _) (fun j => (G j).frame)
    (fun j => (G j).frame_mem_hgpSympStab) π0 u₁ u₂ hpair Nt i
  set a := C.idealRun TeleChain.linkSymp π0 u₂ Nt i +
    C.frameRun TeleChain.linkSymp (fun j => (G j).frame) 0
      (C.idealRec TeleChain.linkSymp π0 u₁ u₂) Nt i
  set b := C.frameRun TeleChain.linkSymp (fun j => (G j).frame) π0 0 Nt i with hb_def
  have hb : b + b = 0 := by
    rw [← two_smul F2 b, show (2 : F2) = 0 from rfl, zero_smul]
  have hab : a = a + b + b := by rw [add_assoc, hb, add_zero]
  rw [hab, map_add, hrd _ hmem, zero_add, hb_def]
  exact C.blockRun_comp_of_inv (fun v => hgpSympCheck H *ᵥ v = 0) (mulVec_zero _) rd
    (map_zero rd) TeleChain.linkSymp (TeleChain.linkAdd false)
    (fun e F hF => hgpSympCheck_linkSymp e F hF)
    (fun e F _ => TeleChain.rd_linkSymp rd hrdX e F) π0 hπ0 _ _
    (fun k F hF => by simpa using (G k).hgpSympCheck_frame _ (hF _))
    (fun k F hF => by simpa using hM k _ (hF _)) Nt i

/-- **The ideal law is the law of the logical run of a uniform logical point.** For an ideal tape
`r` (initial points `π0 r`, ancilla pairs `(u₁ r, u₂ r)`) with law `ν`, whose Bell records are
`idealRec` and whose final records are the final points `idealRun`, starting from the zero frame:
if the joint read-outs of the initial points are uniform on a logical subspace `W` of
`Fin B → O`, the law of the ideal corrected outcomes `idealOut` on `fin` is the law of the final
values of the logical run on `fin`, started from a uniform point of `W`. -/
theorem idealLaw_eq_logical {H : Matrix κ ι F2} (C : TeleChain B T Nt)
    (G : Fin Nt → HGPCSSGate H) [Fintype O] [DecidableEq O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (hrd : ∀ s ∈ hgpSympStab H, rd s = 0) (hrdX : ∀ v, Symp.x v = 0 → rd v = 0)
    (M : Fin Nt → O →ₗ[F2] O)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rd ((G j).frame v) = M j (rd v))
    {R : Type*} [Fintype R] (ν : R → ℝ) (π0 : R → Fin B → Symp (Qb κ ι) F2)
    (hπ0 : ∀ r i, hgpSympCheck H *ᵥ π0 r i = 0) (u₁ u₂ : R → Fin Nt → Symp (Qb κ ι) F2)
    (hpair : ∀ r j, (G j).frame (u₁ r j) + u₂ r j ∈ hgpSympStab H)
    (W : Submodule F2 (Fin B → O))
    (hπ : pushforward (fun r i => rd (π0 r i)) ν = LogicalCSS.unifOn W)
    (fin : Finset (Fin (T + 1) × Fin B)) :
    pushforward (fun r => fun m : fin => idealOut C (fun j => (G j).frame) rd 0
        (C.idealRec TeleChain.linkSymp (π0 r) (u₁ r) (u₂ r))
        (fun m => C.idealRun TeleChain.linkSymp (π0 r) (u₂ r) Nt m.2) m.1) ν =
      pushforward (fun x0 => fun m : fin => C.logicalRun M x0 Nt m.1.2) (LogicalCSS.unifOn W) := by
  rw [← hπ, ← pushforward_comp]
  congr 1
  funext r m
  exact rd_ideal_eq_logicalRun C G rd hrd hrdX M hM (π0 r) (hπ0 r) (u₁ r) (u₂ r) (hpair r)
    m.1.2

end Ideal

/-! ### The logical actions of the identity and of the logical controlled-NOT -/

section Instances

variable {O : Type*} [AddCommGroup O] [Module F2 O] {H : Matrix κ ι F2}

/-- **The identity acts as the identity** on every read-out. -/
theorem rd_frame_identity (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (v : Symp (Qb κ ι) F2) :
    rd ((HGPCSSGate.identity H).frame v) = (LinearMap.id : O →ₗ[F2] O) (rd v) := by
  simp [HGPCSSGate.frame, HGPCSSGate.identity, cssFrame_apply]

/-- **A controlled-NOT on a module over `F2`**: `o ↦ o + f o • t`, for the functional `f` reading
the control and the vector `t` added to the target. -/
def cnotLin (f : O →ₗ[F2] F2) (t : O) : O →ₗ[F2] O :=
  LinearMap.id + f.smulRight t

theorem cnotLin_apply (f : O →ₗ[F2] F2) (t o : O) : cnotLin f t o = o + f o • t :=
  rfl

/-- The controlled-NOT is an involution when the target vector is not read by the control. -/
theorem cnotLin_involutive {f : O →ₗ[F2] F2} {t : O} (hft : f t = 0) :
    Function.Involutive (cnotLin f t) := by
  intro o
  rw [cnotLin_apply, cnotLin_apply, map_add, map_smul, hft, smul_zero, add_zero, add_assoc,
    ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]

/-- **The controlled-NOT** as an invertible linear map. -/
def cnotEquiv {f : O →ₗ[F2] F2} {t : O} (hft : f t = 0) : O ≃ₗ[F2] O :=
  LinearEquiv.ofInvolutive (cnotLin f t) (cnotLin_involutive hft)

theorem cnotEquiv_toLinearMap {f : O →ₗ[F2] F2} {t : O} (hft : f t = 0) :
    (cnotEquiv hft).toLinearMap = cnotLin f t :=
  rfl

/-- **The logical controlled-NOT within one block acts as a controlled-NOT** on every read-out
`rdx` of the `X` part on which the logical `Z` operator `zc` of the control is read by a
functional `f` (`hf`): on vectors of zero syndrome the read-out after the frame correction is
`cnotLin f (rdx xt)` of the read-out. -/
theorem rd_frame_logicalCnot {xt zc : Qb κ ι → F2} (hxt : xt ∈ (hgpEngineCode H).C_Z.dual)
    (hzc : zc ∈ (hgpEngineCode H).C_X.dual) (h : xt ⬝ᵥ zc = 0)
    (rdx : (Qb κ ι → F2) →ₗ[F2] O) (f : O →ₗ[F2] F2)
    (hf : ∀ c ∈ (hgpEngineCode H).C_Z.dual, zc ⬝ᵥ c = f (rdx c))
    (v : Symp (Qb κ ι) F2) (hv : hgpSympCheck H *ᵥ v = 0) :
    (rdx ∘ₗ Symp.x) ((HGPCSSGate.logicalCnot hxt hzc h).frame v) =
      cnotLin f (rdx xt) ((rdx ∘ₗ Symp.x) v) := by
  have hc : Symp.x v ∈ (hgpEngineCode H).C_Z.dual :=
    (hgpHX_mulVec_eq_zero_iff_mem_dual H _).1 (hgpHX_mulVec_x_of_hgpSympCheck hv)
  simp only [LinearMap.comp_apply, HGPCSSGate.frame, HGPCSSGate.logicalCnot, cssFrame_apply,
    Symp.x_mk, logicalCnotX_apply, map_add, map_smul, cnotLin_apply, hf _ hc]

/-- The target vector of the logical controlled-NOT is not read by the control. -/
theorem logicalCnot_hft {xt zc : Qb κ ι → F2} (hxt : xt ∈ (hgpEngineCode H).C_Z.dual)
    (h : xt ⬝ᵥ zc = 0) (rdx : (Qb κ ι → F2) →ₗ[F2] O) (f : O →ₗ[F2] F2)
    (hf : ∀ c ∈ (hgpEngineCode H).C_Z.dual, zc ⬝ᵥ c = f (rdx c)) : f (rdx xt) = 0 := by
  rw [← hf _ hxt, dotProduct_comm, h]

/-- **The read-out of the logical `Z` operators `lz`** on the `X` part:
`c ↦ (lz j ⬝ᵥ c)_j`. -/
def zReadoutX {K : Type*} (lz : K → Qb κ ι → F2) : (Qb κ ι → F2) →ₗ[F2] (K → F2) where
  toFun c j := lz j ⬝ᵥ c
  map_add' c d := by
    funext j
    simp [dotProduct_add]
  map_smul' a c := by
    funext j
    simp [dotProduct_smul]

/-- **The `Z` read-out of a Pauli point**: `zReadoutX lz` of its `X` part. -/
def zReadout {K : Type*} (lz : K → Qb κ ι → F2) : Symp (Qb κ ι) F2 →ₗ[F2] (K → F2) :=
  zReadoutX lz ∘ₗ Symp.x

/-- The `Z` read-out of a logical basis vanishes on the stabilizers. -/
theorem zReadout_stab {K : Type*} [Fintype K] (LB : (hgpEngineCode H).LogicalBasis K) :
    ∀ s ∈ hgpSympStab H, zReadout LB.lz s = 0 := by
  intro s hs
  funext j
  have hx := (CSSCode.mem_sympStab.1 (show s ∈ (hgpEngineCode H).sympStab from hs)).1
  change LB.lz j ⬝ᵥ Symp.x s = 0
  rw [dotProduct_comm]
  exact LinearCode.mem_dual.1 (LB.lz_mem j) _ hx

/-- **The logical controlled-NOT of a logical basis acts as the controlled-NOT of the logical
bits** (Gottesman `arXiv:1310.2984v3`, Section 6, line 443): for the logical controlled-NOT with
control `jc` and target `jt ≠ jc`, on vectors of zero syndrome the `Z` read-out after the frame
correction is `o ↦ o + o jc • e jt` of the `Z` read-out. -/
theorem zReadout_frame_logicalCnot {K : Type*} [Fintype K] [DecidableEq K]
    (LB : (hgpEngineCode H).LogicalBasis K) {jc jt : K} (hne : jc ≠ jt)
    (v : Symp (Qb κ ι) F2) (hv : hgpSympCheck H *ᵥ v = 0) :
    zReadout LB.lz ((HGPCSSGate.logicalCnot (LB.lx_mem jt) (LB.lz_mem jc)
        (LB.dotProduct_of_ne jt jc hne.symm)).frame v) =
      cnotLin (LinearMap.proj jc) (Pi.single jt 1) (zReadout LB.lz v) := by
  have hs : zReadoutX LB.lz (LB.lx jt) = Pi.single jt 1 := by
    funext j
    change LB.lz j ⬝ᵥ LB.lx jt = _
    rw [LB.lz_dotProduct_lx, Pi.single_apply]
  have := rd_frame_logicalCnot (LB.lx_mem jt) (LB.lz_mem jc) (LB.dotProduct_of_ne jt jc hne.symm)
    (zReadoutX LB.lz) (LinearMap.proj jc) (fun _ _ => rfl) v hv
  rw [hs] at this
  exact this

/-- The controlled-NOT of the logical bits is invertible. -/
theorem proj_single_eq_zero {K : Type*} [DecidableEq K] {jc jt : K} (hne : jc ≠ jt) :
    (LinearMap.proj jc : (K → F2) →ₗ[F2] F2) (Pi.single jt 1) = 0 :=
  Pi.single_eq_of_ne hne _

end Instances

/-! ### The bound in total variation against the logical circuit -/

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the corrected outcomes of a chain of teleported logical CSS gates is within `ε`
of the Born law of the logical circuit in total variation** (Gottesman `arXiv:1310.2984v3`,
Theorem 1: the fault-tolerant simulation reproduces the output distribution of the ideal circuit
up to the failure probability). Under the hypotheses of `TeleCSSBound`, take an ideal tape `r`
with law `ν`: initial points `π0 r` of zero syndrome and ancilla pairs `(u₁ r, u₂ r)` satisfying
the pair relation of the frame corrections, with Bell records `idealRec` and final records
`idealRun`, the frame starting at zero. Let `rd` be a read-out vanishing on the stabilizers on
which every gate `G j` acts on vectors of zero syndrome by the invertible logical action `Me j`
(`hM`), and let the joint read-outs of the initial points be uniform on a logical subspace `W` of
`Fin B → O` (`hπ`). Then for every set `fin` of final read-outs after the last step on blocks
alive at the end, the law of the corrected outcomes `teleOut` over the joint noise and the tape is
within `ε` in total variation of the marginal on `fin` of the Born law of the logical circuit
`TeleChain.logicalCirc Me Nt` applied to the logical CSS state `|W⟩`.

**Scope restriction (frame reading of the records; ideal tape; one read-out basis; live
blocks):** the law of the protocol rests on the frame reading of the
records, as in `TeleCSSBound.tvDist_le`, with the restrictions of `TeleCSSBound` (frame level,
CSS gates, perfect initial blocks, Pauli tower faults). The hypotheses on the ideal tape
(`hπ0`, `hπ`, `hpair`) are assumed here; for the tape of the physical circuit they are proved in
`FTQCLean/FT/Tower/PhysIdealTape.lean`; a single read-out map `rd`, that is one basis of read-out,
is used for every final block, and it sees only the `X` parts (`hrdX`); the gates between two
blocks are the links of the chain, logical CNOTs; only blocks alive at the end (`hlive`) are
read. See `docs/paper-gaps/gottesman_unencoding.tex`. -/
theorem TeleCSSBound.tvDist_born_le {H : Matrix κ ι F2} {s K' ℓ : ℕ} {p ε : ℝ}
    (h : TeleCSSBound H S T B s K' ℓ Nt p ε) (C : TeleChain B T Nt)
    (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    (G : Fin Nt → HGPCSSGate H)
    (w : Finset (JointLoc (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κ' : Finset (JointLoc (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κ' Ψ x) (hκ1 : ∀ Ψ, ∑ x, κ' Ψ x = 1)
    {R : Type*} [Fintype R] (ν : R → ℝ) (hν : IsProbDist ν)
    {O : Type*} [AddCommGroup O] [Module F2 O] [Fintype O] [DecidableEq O]
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (hrd : ∀ s ∈ hgpSympStab H, rd s = 0)
    (hrdX : ∀ v, Symp.x v = 0 → rd v = 0) (Me : Fin Nt → O ≃ₗ[F2] O)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rd ((G j).frame v) = Me j (rd v))
    (π0 : R → Fin B → Symp (Qb κ ι) F2) (hπ0 : ∀ r i, hgpSympCheck H *ᵥ π0 r i = 0)
    (u₁ u₂ : R → Fin Nt → Symp (Qb κ ι) F2)
    (hpair : ∀ r j, (G j).frame (u₁ r j) + u₂ r j ∈ hgpSympStab H)
    (W : Submodule F2 (Fin B → O))
    (hπ : pushforward (fun r i => rd (π0 r i)) ν = LogicalCSS.unifOn W)
    (hfin : ∀ m ∈ fin, C.start + C.period * Nt ≤ m.1) (hlive : ∀ m ∈ fin, C.liveRun Nt m.2 = 1) :
    tvDist
      (pushforward
        (fun ωr : JointSampleOf (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
            (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
            (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
              R =>
          fun m : fin => teleOut H C τX τZ decS decS₁ (fun k => (G k).frame) rd 0
            (C.idealRec TeleChain.linkSymp (π0 ωr.2) (u₁ ωr.2) (u₂ ωr.2))
            (fun m => C.idealRun TeleChain.linkSymp (π0 ωr.2) (u₂ ωr.2) Nt m.2)
            (teleErrX C G ℓ effX ωr.1) (teleErrZ C G ℓ effZ ωr.1) m.1)
        fun ωr => jointWeight w κ' ωr.1 * ν ωr.2)
      (pushforward (fun y : Fin B → O => fun m : fin => y m.1.2)
        fun y => ‖LogicalCSS.permVec (C.logicalCirc Me Nt) (LogicalCSS.cssVec W) y‖ ^ 2) ≤ ε := by
  rw [← C.logicalLaw_eq_born Me W fin hlive,
    ← idealLaw_eq_logical C G rd hrd hrdX (fun j => (Me j).toLinearMap) hM ν π0 hπ0 u₁ u₂ hpair
      W hπ fin]
  exact h.tvDist_le C fin τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ G w hw κ'
    hκ0 hκ1 ν hν rd hrd (fun _ => 0) (fun r => C.idealRec TeleChain.linkSymp (π0 r) (u₁ r) (u₂ r))
    (fun r m => C.idealRun TeleChain.linkSymp (π0 r) (u₂ r) Nt m.2) hfin

end SingleShotCSS
