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
writing the result on its output block, and then its link, if any, acting on the read-outs
(`SingleShotCSS.rd_ideal_eq_logicalRun`). The transversal CNOT of a link `(c, t)` acts on
read-outs of the `X` parts as the logical CNOT from block `c` to block `t`
(`TeleChain.rd_linkSymp`), and on read-outs of the `Z` parts as the logical CNOT from `t` to `c`
(`TeleChain.rd_linkSymp_z`; Gottesman `arXiv:1310.2984v3`, Section 6, lines 439–443). When the
joint read-outs of the initial points are uniform on a logical subspace, the ideal law is the law
of the logical run of a uniform point (`SingleShotCSS.idealLaw_eq_logical`).

A final block is measured in the `Z` basis, read out by a read-out `rdx` of the `X` part, or in
the `X` basis, read out by a read-out `rdz` of the `Z` part. The logical outcomes `X0` and `Y0`
of the two bases are paired by a nondegenerate pairing `β`, and the logical actions `Mx j`,
`Mz j` of a gate on the two read-outs are adjoint to each other's inverses. The logical state of
the blocks is then described by the uniform law on the phase-space description
`LogicalCSS.jointSpace β W` of a logical subspace `W` of `Fin B → X0`: the pairs of the
computational outcomes `x ∈ W` and of the `X`-basis outcomes in the annihilator of `W`. On blocks
alive at the end, the law of the logical run on pairs, each block reduced to the read-out of its
basis `bas`, is the Born law of the logical circuit acting on the logical CSS state `|W⟩` and
measured in the bases `bas` (`SingleShotBlocks.TeleChain.logicalLaw_eq_born`). The subspace `W`
need not be a product over the blocks: an encoded Bell pair on two blocks gives the diagonal,
and the outcomes of its blocks are then correlated within each basis. The logical circuit is the
unitary `TeleChain.logicalCirc false`: step `j` exchanges the contents of its data block and its
output block, applying `M j` on the way to the output (`TeleChain.swapStep`), and then applies
the CNOT of its link (`TeleChain.linkStep`); on the `X` basis it acts by the circuit
`TeleChain.logicalCirc true` of the dual actions (`TeleChain.piPair_logicalCirc`). On alive
blocks (`TeleChain.liveRun`: the two blocks of a link stay alive when both are) the logical run
of each sector agrees with the logical circuit of that sector
(`TeleChain.logicalRun_eq_logicalCirc`). The blocks occupied from the blocks of the initial pairs
(`TeleChain.occRun` of `TeleChain.initOcc`) are alive (`TeleChain.liveRun_of_occRun`), and on them
the logical run does not see the values of the blocks holding no initial pair
(`TeleChain.logicalRun_eq_zero_of_occRun`).

Combined with `SingleShotCSS.TeleCSSBound.tvDist_le` this gives the bound in total variation
between the protocol's corrected outcomes, each final block measured in its basis, and the Born
law of the logical circuit (`SingleShotCSS.TeleCSSBound.tvDist_born_le`).

The logical actions of the identity and of the logical controlled-NOT within one block are
computed for read-outs of the `X` part (`SingleShotCSS.rd_frame_identity`,
`SingleShotCSS.rd_frame_logicalCnot`); for the read-out of the logical `Z` operators of a logical
basis the logical controlled-NOT acts as the controlled-NOT `o ↦ o + o c • e t` of the logical
bits (`SingleShotCSS.zReadout_frame_logicalCnot`).

## Main definitions

* `SingleShotBlocks.TeleChain.logicalRun`, `SingleShotBlocks.TeleChain.liveRun`,
  `SingleShotBlocks.TeleChain.initOcc`, `SingleShotBlocks.TeleChain.occRun`,
  `SingleShotBlocks.TeleChain.linkXZ`.
* `SingleShotBlocks.TeleChain.swapStep`, `SingleShotBlocks.TeleChain.logicalCirc`.
* `SingleShotCSS.cnotLin`, `SingleShotCSS.cnotEquiv`, `SingleShotCSS.zReadout`.

## Main statements

* `SingleShotBlocks.TeleChain.liveRun_of_occRun`,
  `SingleShotBlocks.TeleChain.logicalRun_eq_zero_of_occRun`.
* `SingleShotBlocks.TeleChain.logicalRun_eq_logicalCirc`,
  `SingleShotBlocks.TeleChain.piPair_logicalCirc`,
  `SingleShotBlocks.TeleChain.logicalLaw_eq_born`.
* `SingleShotCSS.rd_ideal_eq_logicalRun`, `SingleShotCSS.idealLaw_eq_logical`.
* `SingleShotCSS.TeleCSSBound.tvDist_born_le`.

The statements before the last one are exact, with every hypothesis explicit. The restrictions
of the comparison with the logical circuit (the ideal tape, alive blocks) are recorded once, in
the scope restriction of `SingleShotCSS.TeleCSSBound.tvDist_born_le`.
-/

open Finset Matrix ConstantOverheadCircuit

namespace SingleShotBlocks.TeleChain

variable {B T Nt : ℕ} (C : TeleChain B T Nt)

section Logical

variable {O : Type*} [AddCommGroup O] [Module F2 O]

/-- **The logical run of a chain**: block `i` starts with the logical value `x0 i`, step `j`
writes `M j` of the value of its data block on its output block, and clears its data block and
its first ancilla block; the link of step `j` acts on the values by `lk` (on read-outs of the `X`
parts the logical transversal CNOT `linkAdd false`, on read-outs of the `Z` parts
`linkAdd true`, on pairs of both `linkXZ`). -/
def logicalRun (lk : Fin B × Fin B → (Fin B → O) → Fin B → O) (M : Fin Nt → O →ₗ[F2] O)
    (x0 : Fin B → O) : ℕ → Fin B → O :=
  C.blockRun lk x0 fun j x => M j (x (C.gate j).data)

/-- The action of a link on the alive blocks: both blocks of the link stay alive when both
are alive. -/
def linkLive (e : Fin B × Fin B) (F : Fin B → F2) : Fin B → F2 :=
  fun i => if i = e.1 ∨ i = e.2 then F e.1 * F e.2 else F i

/-- **The alive blocks**: every block is alive at the start, step `j` makes its output block
alive exactly when its data block is, and kills its data block and its first ancilla block; the
two blocks of a link stay alive when both are. A block is alive when `liveRun` is `1`. -/
def liveRun : ℕ → Fin B → F2 :=
  C.blockRun linkLive (fun _ => 1) fun j x => x (C.gate j).data

/-- **The blocks holding initial pairs**: `1` on the blocks `i₁ j`, `i₂ j` of the initial pairs,
`0` elsewhere. -/
def initOcc {Ni : ℕ} (i₁ i₂ : Fin Ni → Fin B) : Fin B → F2 :=
  fun i => if ∃ j, i₁ j = i ∨ i₂ j = i then 1 else 0

/-- **The occupied blocks** from the occupation `F0` at the start, in the dynamics of `liveRun`:
step `j` occupies its output block exactly when its data block is occupied and frees its data
block and its first ancilla block; the two blocks of a link stay occupied when both are. -/
def occRun (F0 : Fin B → F2) : ℕ → Fin B → F2 :=
  C.blockRun linkLive F0 fun j x => x (C.gate j).data

private theorem f2_mul_eq_one {a b : F2} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  revert a b
  decide

/-- A link keeps the occupation larger on a larger occupation. -/
theorem linkApply_live_mono (k : Fin Nt) {F G : Fin B → F2} (h : ∀ j, F j = 1 → G j = 1)
    (i : Fin B) (hi : C.linkApply linkLive k F i = 1) : C.linkApply linkLive k G i = 1 := by
  rcases hl : C.link k with _ | e
  · rw [C.linkApply_of_none _ hl] at hi ⊢
    exact h i hi
  · rw [C.linkApply_of_some _ hl] at hi ⊢
    simp only [linkLive] at hi ⊢
    split_ifs at hi ⊢ with he
    · obtain ⟨h1, h2⟩ := f2_mul_eq_one hi
      rw [h _ h1, h _ h2, mul_one]
    · exact h i hi

/-- **The occupation grows with the occupation at the start.** -/
theorem occRun_mono {F G : Fin B → F2} (h : ∀ i, F i = 1 → G i = 1) :
    ∀ n i, C.occRun F n i = 1 → C.occRun G n i = 1 := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i hi
    by_cases hn : n < Nt
    · simp only [occRun] at ih hi ⊢
      rw [blockRun_succ _ _ _ _ hn] at hi ⊢
      refine C.linkApply_live_mono _ (fun j hj => ?_) i hi
      split_ifs at hj ⊢ with h2 h01
      · exact ih _ hj
      · exact absurd hj (by decide)
      · exact ih _ hj
    · simp only [occRun, blockRun, hn, dite_false] at ih hi ⊢
      exact ih i hi

/-- A block occupied from any occupation at the start is alive. -/
theorem liveRun_of_occRun {F : Fin B → F2} {n : ℕ} {i : Fin B} (h : C.occRun F n i = 1) :
    C.liveRun n i = 1 :=
  C.occRun_mono (G := fun _ => 1) (fun _ _ => rfl) n i h

/-- **The logical run of values vanishing on the occupied blocks at the start vanishes on the
occupied blocks**, for a link action `lk` that writes `0` on the blocks kept occupied by the
link when the values vanish on the occupied blocks (`hlk`). -/
theorem logicalRun_eq_zero_of_occRun (lk : Fin B × Fin B → (Fin B → O) → Fin B → O)
    (hlk : ∀ e (V : Fin B → O) (G : Fin B → F2), (∀ j, G j = 1 → V j = 0) →
      ∀ i, linkLive e G i = 1 → lk e V i = 0)
    (M : Fin Nt → O →ₗ[F2] O) {F0 : Fin B → F2} {x0 : Fin B → O}
    (h0 : ∀ i, F0 i = 1 → x0 i = 0) :
    ∀ n i, C.occRun F0 n i = 1 → C.logicalRun lk M x0 n i = 0 := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro i hi
    by_cases hn : n < Nt
    · simp only [occRun, logicalRun] at ih hi ⊢
      rw [blockRun_succ _ _ _ _ hn] at hi ⊢
      have hpre : ∀ j, (if j = (C.gate ⟨n, hn⟩).anc₂ then
            C.blockRun linkLive F0 (fun j x => x (C.gate j).data) n (C.gate ⟨n, hn⟩).data
          else if j = (C.gate ⟨n, hn⟩).data ∨ j = (C.gate ⟨n, hn⟩).anc₁ then 0
          else C.blockRun linkLive F0 (fun j x => x (C.gate j).data) n j) = 1 →
          (if j = (C.gate ⟨n, hn⟩).anc₂ then
            M ⟨n, hn⟩ (C.blockRun lk x0 (fun j x => M j (x (C.gate j).data)) n
              (C.gate ⟨n, hn⟩).data)
          else if j = (C.gate ⟨n, hn⟩).data ∨ j = (C.gate ⟨n, hn⟩).anc₁ then 0
          else C.blockRun lk x0 (fun j x => M j (x (C.gate j).data)) n j) = 0 := by
        intro j hj
        split_ifs at hj ⊢ with h2 h01
        · rw [ih _ hj, map_zero]
        · rfl
        · exact ih _ hj
      rcases hl : C.link ⟨n, hn⟩ with _ | e
      · rw [C.linkApply_of_none _ hl] at hi ⊢
        exact hpre i hi
      · rw [C.linkApply_of_some _ hl] at hi ⊢
        exact hlk e _ _ hpre i hi
    · simp only [occRun, logicalRun, blockRun, hn, dite_false] at ih hi ⊢
      exact ih i hi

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

/-- **The logical transversal CNOT** of the link `e` in the sector `rev`: `x ↦ x + x_c` on block
`t`, for `(c, t) = linkPair rev e` (from `e.1` to `e.2` on the computational basis, from `e.2` to
`e.1` on the `X` basis). -/
def linkLin (rev : Bool) (e : Fin B × Fin B) : (Fin B → O) →ₗ[F2] (Fin B → O) where
  toFun := linkAdd rev e
  map_add' := linkAdd_add rev e
  map_smul' c x := by
    funext i
    simp only [linkAdd, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [smul_add]

theorem linkLin_involutive (rev : Bool) {e : Fin B × Fin B} (h : e.1 ≠ e.2) :
    Function.Involutive (linkLin (O := O) rev e) := by
  have h' := linkPair_ne (rev := rev) h
  intro x
  funext i
  simp only [linkLin, LinearMap.coe_mk, AddHom.coe_mk, linkAdd, h', ↓reduceIte]
  split_ifs
  · rw [add_assoc, ← two_smul F2 (x _), show (2 : F2) = 0 from rfl, zero_smul, add_zero]
  · rfl

/-- **The logical link of step `k`** in the sector `rev`: the logical transversal CNOT of its
link, or the identity. -/
def linkStep (rev : Bool) (k : Fin Nt) : (Fin B → O) ≃ₗ[F2] (Fin B → O) :=
  match h : C.link k with
  | none => LinearEquiv.refl F2 _
  | some e => LinearEquiv.ofInvolutive (linkLin rev e) (linkLin_involutive rev (C.link_ne k e h))

theorem linkStep_apply (rev : Bool) (k : Fin Nt) (x : Fin B → O) :
    C.linkStep rev k x = C.linkApply (linkAdd rev) k x := by
  unfold linkStep
  split
  · next h => rw [C.linkApply_of_none _ h]; rfl
  · next e h => rw [C.linkApply_of_some _ h]; rfl

/-- The step of the logical circuit before round `n` in the sector `rev`: `swapStep` of gate `n`
followed by the logical link of step `n`, or the identity after the last gate. -/
def circStep (rev : Bool) (Me : Fin Nt → O ≃ₗ[F2] O) (n : ℕ) : (Fin B → O) ≃ₗ[F2] (Fin B → O) :=
  if h : n < Nt then (swapStep (Me ⟨n, h⟩) (C.gate ⟨n, h⟩)).trans (C.linkStep rev ⟨n, h⟩)
  else LinearEquiv.refl F2 _

/-- **The logical circuit of a chain**: the product of its first `n` steps `circStep`. In the
sector `false` it is the permutation of the logical computational basis of the `B` blocks
effected by the circuit; in the sector `true`, with the actions dual to those of the sector
`false`, its permutation of the logical `X` basis (`TeleChain.piPair_logicalCirc`). -/
def logicalCirc (rev : Bool) (Me : Fin Nt → O ≃ₗ[F2] O) : ℕ → (Fin B → O) ≃ₗ[F2] (Fin B → O)
  | 0 => LinearEquiv.refl F2 _
  | n + 1 => (logicalCirc rev Me n).trans (C.circStep rev Me n)

omit [Module F2 O] in
/-- A link agrees on two carried logical values on the blocks alive after it, when they agree on
the blocks alive before it. -/
theorem linkApply_eq_of_live (rev : Bool) (k : Fin Nt) (Wl : Fin B → F2) (Wv S : Fin B → O)
    (h : ∀ j, Wl j = 1 → Wv j = S j) (i : Fin B) (hi : C.linkApply linkLive k Wl i = 1) :
    C.linkApply (linkAdd rev) k Wv i = C.linkApply (linkAdd rev) k S i := by
  rcases hl : C.link k with _ | e
  · rw [C.linkApply_of_none _ hl] at hi
    rw [C.linkApply_of_none _ hl, C.linkApply_of_none _ hl]
    exact h i hi
  · rw [C.linkApply_of_some _ hl] at hi
    rw [C.linkApply_of_some _ hl, C.linkApply_of_some _ hl]
    have hc : ∀ j, j = (linkPair rev e).1 ∨ j = (linkPair rev e).2 → j = e.1 ∨ j = e.2 := by
      intro j hj
      cases rev <;> simp only [linkPair, Bool.false_eq_true, ↓reduceIte, Prod.fst_swap,
        Prod.snd_swap] at hj <;> tauto
    simp only [linkLive] at hi
    simp only [linkAdd]
    split_ifs at hi with hie
    · obtain ⟨h1, h2⟩ := f2_mul_eq_one hi
      have hW : ∀ j, j = e.1 ∨ j = e.2 → Wv j = S j := by
        rintro j (rfl | rfl)
        · exact h _ h1
        · exact h _ h2
      split_ifs with ht
      · rw [hW i hie, hW _ (hc _ (Or.inl rfl))]
      · exact hW i hie
    · have ht : i ≠ (linkPair rev e).2 := fun ht => hie (hc i (Or.inr ht))
      simp only [ht, ↓reduceIte]
      exact h i hi

/-- **On alive blocks the logical run is the logical circuit**: for invertible logical actions
`Me j`, the value of an alive block in the logical run of the sector `rev` is its value under the
logical circuit of the sector `rev`. -/
theorem logicalRun_eq_logicalCirc (rev : Bool) (Me : Fin Nt → O ≃ₗ[F2] O) (x0 : Fin B → O) :
    ∀ n i, C.liveRun n i = 1 →
      C.logicalRun (linkAdd rev) (fun j => (Me j).toLinearMap) x0 n i =
        C.logicalCirc rev Me n x0 i := by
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
      refine C.linkApply_eq_of_live rev _ _ _ _ (fun j hj => ?_) i hi
      rw [swapStep_apply]
      by_cases h2 : j = (C.gate ⟨n, hn⟩).anc₂
      · simp only [h2, ↓reduceIte] at hj ⊢
        rw [LinearEquiv.coe_toLinearMap, ih _ hj]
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

/-- **A read-out of the `Z` part sees the link as the reversed logical transversal CNOT**
(Gottesman `arXiv:1310.2984v3`, Section 6: the transversal CNOT copies `Z` errors from the
target to the control): if `rd` vanishes on the Pauli points with zero `Z` part, then `rd` of the
link applied to Pauli points is the link `linkAdd true` applied to their read-outs. -/
theorem rd_linkSymp_z {Q : Type*} (rd : Symp Q F2 →ₗ[F2] O)
    (hrdZ : ∀ v, Symp.z v = 0 → rd v = 0) (e : Fin B × Fin B) (F : Fin B → Symp Q F2)
    (i : Fin B) : rd (linkSymp e F i) = linkAdd true e (fun j => rd (F j)) i := by
  have key : ∀ v w : Symp Q F2, Symp.z v = Symp.z w → rd v = rd w := fun v w h => by
    rw [← sub_eq_zero, ← map_sub]
    exact hrdZ _ (by rw [map_sub, h, sub_self])
  simp only [linkAdd, linkPair, ↓reduceIte, Prod.fst_swap, Prod.snd_swap]
  split_ifs with h
  · rw [← map_add]
    refine key _ _ (funext fun q => ?_)
    simp [linkSymp, linkAdd, linkPair, h]
  · refine key _ _ (funext fun q => ?_)
    simp [linkSymp, linkAdd, linkPair, h]

end Logical

section Mixed

variable {X0 Y0 : Type*} [AddCommGroup X0] [Module F2 X0] [AddCommGroup Y0] [Module F2 Y0]

/-- **The action of a link on pairs of logical values** (the read-outs of the `X` and of the `Z`
part): the `X` values are added from the control `e.1` to the target `e.2`, and the `Z` values
from the target to the control. -/
def linkXZ (e : Fin B × Fin B) (F : Fin B → X0 × Y0) : Fin B → X0 × Y0 :=
  fun i => (linkAdd false e (fun j => (F j).1) i, linkAdd true e (fun j => (F j).2) i)

omit [Module F2 X0] [Module F2 Y0] in
theorem linkXZ_add (e : Fin B × Fin B) (F G : Fin B → X0 × Y0) :
    linkXZ e (F + G) = linkXZ e F + linkXZ e G := by
  funext i
  simp only [linkXZ, linkAdd, Pi.add_apply, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  congr 1 <;> split_ifs <;> abel

/-- A read-out of both parts, `rdx` of the `X` part and `rdz` of the `Z` part, sees the link as
`linkXZ`. -/
theorem prod_linkSymp {Q : Type*} (rdx : Symp Q F2 →ₗ[F2] X0) (rdz : Symp Q F2 →ₗ[F2] Y0)
    (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0) (hrdZ : ∀ v, Symp.z v = 0 → rdz v = 0)
    (e : Fin B × Fin B) (F : Fin B → Symp Q F2) (i : Fin B) :
    (rdx.prod rdz) (linkSymp e F i) = linkXZ e (fun j => (rdx.prod rdz) (F j)) i :=
  Prod.ext (rd_linkSymp rdx hrdX e F i) (rd_linkSymp_z rdz hrdZ e F i)

omit [Module F2 X0] [Module F2 Y0] in
/-- The action of a link on pairs writes `0` on the blocks it keeps occupied, when the pairs
vanish on the occupied blocks. -/
theorem linkXZ_eq_zero_of_live (e : Fin B × Fin B) (V : Fin B → X0 × Y0) (G : Fin B → F2)
    (h : ∀ j, G j = 1 → V j = 0) (i : Fin B) (hi : linkLive e G i = 1) : linkXZ e V i = 0 := by
  simp only [linkLive] at hi
  simp only [linkXZ, linkAdd, linkPair, Bool.false_eq_true, ↓reduceIte, Prod.fst_swap,
    Prod.snd_swap]
  split_ifs at hi with he
  · obtain ⟨h1, h2⟩ := f2_mul_eq_one hi
    rcases he with rfl | rfl <;> simp [h _ h1, h _ h2]
  · have h1 : i ≠ e.1 := fun h' => he (Or.inl h')
    have h2 : i ≠ e.2 := fun h' => he (Or.inr h')
    simp [h1, h2, h i hi]

/-- **The logical run on pairs is the pair of the logical runs of the two sectors**: the
`X` values run with the links `linkAdd false` and the actions `Mx`, the `Z` values with the
links `linkAdd true` and the actions `Mz`. -/
theorem logicalRun_linkXZ (Mx : Fin Nt → X0 →ₗ[F2] X0) (Mz : Fin Nt → Y0 →ₗ[F2] Y0)
    (p : Fin B → X0 × Y0) (n : ℕ) (i : Fin B) :
    C.logicalRun linkXZ (fun j => (Mx j).prodMap (Mz j)) p n i =
      (C.logicalRun (linkAdd false) Mx (LogicalCSS.xPart p) n i,
        C.logicalRun (linkAdd true) Mz (LogicalCSS.zPart p) n i) :=
  Prod.ext
    (C.blockRun_comp_of_inv (fun _ => True) trivial Prod.fst rfl linkXZ (linkAdd false)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => rfl) p (fun _ => trivial) _ _
      (fun _ _ _ => trivial) (fun _ _ _ => rfl) n i)
    (C.blockRun_comp_of_inv (fun _ => True) trivial Prod.snd rfl linkXZ (linkAdd true)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => rfl) p (fun _ => trivial) _ _
      (fun _ _ _ => trivial) (fun _ _ _ => rfl) n i)

/-- **A step of the logical circuit preserves the pairing** of the computational and the `X`
basis, when the action `Mz` is adjoint to the inverse of `Mx` (`hadj`). -/
theorem piPair_swapStep (β : X0 →ₗ[F2] Y0 →ₗ[F2] F2) (Mx : X0 ≃ₗ[F2] X0) (Mz : Y0 ≃ₗ[F2] Y0)
    (hadj : ∀ x z, β (Mx x) (Mz z) = β x z) (g : TeleGate B) (x : Fin B → X0)
    (z : Fin B → Y0) :
    LogicalCSS.piPair β (swapStep Mx g x) (swapStep Mz g z) = LogicalCSS.piPair β x z := by
  simp only [LogicalCSS.piPair_apply]
  refine Fintype.sum_equiv (Equiv.swap g.anc₂ g.data) _ _ fun i => ?_
  rw [swapStep_apply, swapStep_apply]
  by_cases h2 : i = g.anc₂
  · subst h2
    simp only [↓reduceIte, Equiv.swap_apply_left, hadj]
  · by_cases hd : i = g.data
    · subst hd
      have h := hadj (Mx.symm (x g.anc₂)) (Mz.symm (z g.anc₂))
      simp only [LinearEquiv.apply_symm_apply] at h
      simp only [h2, ↓reduceIte, Equiv.swap_apply_right, h]
    · simp only [h2, hd, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h2 hd]

/-- **A logical transversal CNOT preserves the pairing**: the `X` values added from the control
to the target and the `Z` values from the target to the control. -/
theorem piPair_linkAdd (β : X0 →ₗ[F2] Y0 →ₗ[F2] F2) {e : Fin B × Fin B} (he : e.1 ≠ e.2)
    (x : Fin B → X0) (z : Fin B → Y0) :
    LogicalCSS.piPair β (linkAdd false e x) (linkAdd true e z) = LogicalCSS.piPair β x z := by
  have key : ∀ i, β (linkAdd false e x i) (linkAdd true e z i) = β (x i) (z i) +
      ((if i = e.1 then β (x e.1) (z e.2) else 0) + if i = e.2 then β (x e.1) (z e.2) else 0) := by
    intro i
    simp only [linkAdd, linkPair, Bool.false_eq_true, ↓reduceIte, Prod.fst_swap, Prod.snd_swap]
    by_cases h1 : i = e.1
    · subst h1
      simp [he, map_add]
    · by_cases h2 : i = e.2
      · subst h2
        simp [h1, map_add, LinearMap.add_apply]
      · simp [h1, h2]
  simp only [LogicalCSS.piPair_apply, key, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [CharTwo.add_self_eq_zero, add_zero]

/-- The logical link of a step preserves the pairing, in the sector `false` on the computational
basis and in the sector `true` on the `X` basis. -/
theorem piPair_linkStep (β : X0 →ₗ[F2] Y0 →ₗ[F2] F2) (k : Fin Nt) (x : Fin B → X0)
    (z : Fin B → Y0) :
    LogicalCSS.piPair β (C.linkStep false k x) (C.linkStep true k z) =
      LogicalCSS.piPair β x z := by
  rw [linkStep_apply, linkStep_apply]
  rcases hl : C.link k with _ | e
  · rw [C.linkApply_of_none _ hl, C.linkApply_of_none _ hl]
  · rw [C.linkApply_of_some _ hl, C.linkApply_of_some _ hl]
    exact piPair_linkAdd β (C.link_ne k e hl) x z

/-- **The logical circuit of the sector `true` with the dual actions is adjoint to the inverse of
that of the sector `false`**: a logical CNOT circuit permuting the computational basis by
`logicalCirc false Mx n` permutes the `X` basis by `logicalCirc true Mz n`. -/
theorem piPair_logicalCirc (β : X0 →ₗ[F2] Y0 →ₗ[F2] F2) (Mx : Fin Nt → X0 ≃ₗ[F2] X0)
    (Mz : Fin Nt → Y0 ≃ₗ[F2] Y0) (hadj : ∀ j x z, β (Mx j x) (Mz j z) = β x z) (n : ℕ)
    (x : Fin B → X0) (z : Fin B → Y0) :
    LogicalCSS.piPair β (C.logicalCirc false Mx n x) (C.logicalCirc true Mz n z) =
      LogicalCSS.piPair β x z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [logicalCirc, logicalCirc, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← ih]
    unfold circStep
    split_ifs with hn
    · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, piPair_linkStep,
        piPair_swapStep β _ _ (hadj _)]
    · rfl

/-- **The law of the logical run on alive blocks is the Born law of the logical circuit, with
each block measured in the computational or in the `X` basis** (Gottesman `arXiv:1310.2984v3`,
Theorem 1). Let `β` be a nondegenerate pairing of the logical computational outcomes `X0` of a
block with its logical `X`-basis outcomes `Y0`, and let each gate act on the read-outs of the
`Z` part by the action `Mz j` adjoint to the inverse of its action `Mx j` on the read-outs of
the `X` part (`hadj`). If the initial pairs of logical values are uniform on the phase-space
description `jointSpace β W` of a logical subspace `W` of `Fin B → X0` and every block read in
`fin` is alive at the end, then the law of the final pairs of the logical run on `fin`, each
reduced to its `X` value when the block is measured in the computational basis
(`bas i = false`) and to its `Z` value when it is measured in the `X` basis (`bas i = true`),
is the marginal on `fin` of the Born law of the logical circuit `logicalCirc false Mx Nt`
applied to the logical CSS state `|W⟩` and measured in the bases `bas`. -/
theorem logicalLaw_eq_born [Fintype X0] [Fintype Y0] [DecidableEq X0] [DecidableEq Y0]
    (β : X0 →ₗ[F2] Y0 →ₗ[F2] F2) (hl : ∀ x, (∀ y, β x y = 0) → x = 0)
    (hr : ∀ y, (∀ x, β x y = 0) → y = 0) (Mx : Fin Nt → X0 ≃ₗ[F2] X0)
    (Mz : Fin Nt → Y0 ≃ₗ[F2] Y0) (hadj : ∀ j x z, β (Mx j x) (Mz j z) = β x z)
    (W : Submodule F2 (Fin B → X0)) (bas : Fin B → Bool) (fin : Finset (Fin (T + 1) × Fin B))
    (hlive : ∀ m ∈ fin, C.liveRun Nt m.2 = 1) :
    ComposableFT.pushforward
        (fun p => fun m : fin => LogicalCSS.selPair (bas m.val.2)
          (C.logicalRun linkXZ (fun j => (Mx j).toLinearMap.prodMap (Mz j).toLinearMap) p Nt
            m.val.2))
        (LogicalCSS.unifOn (LogicalCSS.jointSpace β W)) =
      ComposableFT.pushforward (fun y : Fin B → X0 × Y0 => fun m : fin => y m.val.2)
        fun y => ‖LogicalCSS.mixedAmp β bas
          (LogicalCSS.permVec (C.logicalCirc false Mx Nt) (LogicalCSS.cssVec W)) y‖ ^ 2 := by
  rw [LogicalCSS.norm_mixedAmp_permVec_cssVec_sq β hl hr,
    LogicalCSS.jointSpace_map β _ (C.logicalCirc true Mz Nt)
      (C.piPair_logicalCirc β Mx Mz hadj Nt) W,
    ← LogicalCSS.pushforward_unifOn, ← LogicalCSS.pushforward_unifOn,
    ← ComposableFT.pushforward_comp, ← ComposableFT.pushforward_comp]
  congr 1
  funext p m
  simp only [Function.comp_apply, LogicalCSS.selLin_apply, LogicalCSS.pairMap_apply,
    LinearEquiv.coe_toLinearMap]
  rw [logicalRun_linkXZ, C.logicalRun_eq_logicalCirc false Mx _ Nt _ (hlive _ m.property),
    C.logicalRun_eq_logicalCirc true Mz _ Nt _ (hlive _ m.property)]

end Mixed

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
vanishing on the stabilizers which sees the links as the action `lk` on read-outs (`hlk`; for a
read-out of the `X` part `TeleChain.rd_linkSymp`, of the `Z` part `TeleChain.rd_linkSymp_z`, of
both `TeleChain.prod_linkSymp`), and let the logical action `M j` of gate `j` describe `rd` after
the frame correction on vectors of zero syndrome (`hM`). If the initial points have zero syndrome
and each ancilla pair satisfies the pair relation of the frame correction, then the read-out of
the point of every block plus the Pauli frame kept from the noiseless records is the logical run
of the read-outs of the initial points. -/
theorem rd_ideal_eq_logicalRun {H : Matrix κ ι F2} (C : TeleChain B T Nt)
    (G : Fin Nt → HGPCSSGate H) (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (hrd : ∀ s ∈ hgpSympStab H, rd s = 0) (lk : Fin B × Fin B → (Fin B → O) → Fin B → O)
    (hlk : ∀ e F i, rd (TeleChain.linkSymp e F i) = lk e (fun j => rd (F j)) i)
    (M : Fin Nt → O →ₗ[F2] O)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rd ((G j).frame v) = M j (rd v))
    (π0 : Fin B → Symp (Qb κ ι) F2) (hπ0 : ∀ i, hgpSympCheck H *ᵥ π0 i = 0)
    (u₁ u₂ : Fin Nt → Symp (Qb κ ι) F2)
    (hpair : ∀ j, (G j).frame (u₁ j) + u₂ j ∈ hgpSympStab H) (i : Fin B) :
    rd (C.idealRun TeleChain.linkSymp π0 u₂ Nt i +
        C.frameRun TeleChain.linkSymp (fun j => (G j).frame) 0
          (C.idealRec TeleChain.linkSymp π0 u₁ u₂) Nt i) =
      C.logicalRun lk M (fun i => rd (π0 i)) Nt i := by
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
    (map_zero rd) TeleChain.linkSymp lk
    (fun e F hF => hgpSympCheck_linkSymp e F hF)
    (fun e F _ => hlk e F) π0 hπ0 _ _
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
    (hrd : ∀ s ∈ hgpSympStab H, rd s = 0) (lk : Fin B × Fin B → (Fin B → O) → Fin B → O)
    (hlk : ∀ e F i, rd (TeleChain.linkSymp e F i) = lk e (fun j => rd (F j)) i)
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
        (fun m => C.idealRun TeleChain.linkSymp (π0 r) (u₂ r) Nt m.2) m.val) ν =
      pushforward (fun x0 => fun m : fin => C.logicalRun lk M x0 Nt m.val.2)
        (LogicalCSS.unifOn W) := by
  rw [← hπ, ← pushforward_comp]
  congr 1
  funext r m
  exact rd_ideal_eq_logicalRun C G rd hrd lk hlk M hM (π0 r) (hπ0 r) (u₁ r) (u₂ r) (hpair r)
    m.val.2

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
/-- **The law of the corrected outcomes of a chain of teleported logical CSS gates, each final
block measured in the `Z` or in the `X` basis, is within `ε` of the Born law of the logical
circuit in total variation** (Gottesman `arXiv:1310.2984v3`, Theorem 1: the fault-tolerant
simulation reproduces the output distribution of the ideal circuit up to the failure
probability). Under the hypotheses of `TeleCSSBound`, take an ideal tape `r` with law `ν`:
initial points `π0 r` of zero syndrome and ancilla pairs `(u₁ r, u₂ r)` satisfying the pair
relation of the frame corrections, with Bell records `idealRec` and final records `idealRun`, the
frame starting at zero. Let `rdx` read the `X` parts (logical outcomes `X0` of a block measured
in the `Z` basis) and `rdz` the `Z` parts (logical outcomes `Y0` of a block measured in the `X`
basis), both vanishing on the stabilizers, paired by a nondegenerate pairing `β`; let every gate
`G j` act on vectors of zero syndrome by the invertible logical actions `Mx j` on `rdx` and
`Mz j` on `rdz` (`hMx`, `hMz`), adjoint to each other's inverses (`hadj`); and let the joint
read-outs of the initial points be uniform on the phase-space description `jointSpace β W` of a
logical subspace `W` of `Fin B → X0` (`hπ`). Then for every set `fin` of final read-outs after
the last step on blocks alive at the end, with block `i` measured in the `X` basis when
`bas i = true` and in the `Z` basis otherwise (the controller decoding the read-out `rdz`,
respectively `rdx`, of the corrected outcome `teleOut`), the law of these outcomes over the joint
noise and the tape is within `ε` in total variation of the marginal on `fin` of the Born law of
the logical circuit `TeleChain.logicalCirc false Mx Nt` applied to the logical CSS state `|W⟩`
and measured in the bases `bas`.

**Scope restriction (frame reading of the records; ideal tape; live blocks):** the law of the
protocol rests on the frame reading of the records, as in `TeleCSSBound.tvDist_le`, with the
restrictions of `TeleCSSBound` (frame level, CSS gates, perfect initial blocks, Pauli tower
faults). The hypotheses on the ideal tape (`hπ0`, `hπ`, `hpair`) are assumed here; for the tape
of the physical circuit they are proved in `FTQCLean/FT/Tower/PhysIdealTape.lean`; the gates
between two blocks are the links of the chain, logical CNOTs; only blocks alive at the end
(`hlive`) are read. See `docs/paper-gaps/gottesman_unencoding.tex`. -/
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
    {X0 Y0 : Type*} [AddCommGroup X0] [Module F2 X0] [Fintype X0] [DecidableEq X0]
    [AddCommGroup Y0] [Module F2 Y0] [Fintype Y0] [DecidableEq Y0]
    (rdx : Symp (Qb κ ι) F2 →ₗ[F2] X0) (rdz : Symp (Qb κ ι) F2 →ₗ[F2] Y0)
    (hrdx : ∀ s ∈ hgpSympStab H, rdx s = 0) (hrdz : ∀ s ∈ hgpSympStab H, rdz s = 0)
    (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0) (hrdZ : ∀ v, Symp.z v = 0 → rdz v = 0)
    (β : X0 →ₗ[F2] Y0 →ₗ[F2] F2) (hl : ∀ x, (∀ y, β x y = 0) → x = 0)
    (hr : ∀ y, (∀ x, β x y = 0) → y = 0) (Mx : Fin Nt → X0 ≃ₗ[F2] X0)
    (Mz : Fin Nt → Y0 ≃ₗ[F2] Y0) (hadj : ∀ j x z, β (Mx j x) (Mz j z) = β x z)
    (hMx : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rdx ((G j).frame v) = Mx j (rdx v))
    (hMz : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rdz ((G j).frame v) = Mz j (rdz v))
    (π0 : R → Fin B → Symp (Qb κ ι) F2) (hπ0 : ∀ r i, hgpSympCheck H *ᵥ π0 r i = 0)
    (u₁ u₂ : R → Fin Nt → Symp (Qb κ ι) F2)
    (hpair : ∀ r j, (G j).frame (u₁ r j) + u₂ r j ∈ hgpSympStab H)
    (W : Submodule F2 (Fin B → X0))
    (hπ : pushforward (fun r i => (rdx.prod rdz) (π0 r i)) ν =
      LogicalCSS.unifOn (LogicalCSS.jointSpace β W))
    (bas : Fin B → Bool)
    (hfin : ∀ m ∈ fin, C.start + C.period * Nt ≤ m.1) (hlive : ∀ m ∈ fin, C.liveRun Nt m.2 = 1) :
    tvDist
      (pushforward
        (fun ωr : JointSampleOf (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
            (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
            (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
              R =>
          fun m : fin => LogicalCSS.selPair (bas m.val.2)
            (teleOut H C τX τZ decS decS₁ (fun k => (G k).frame) (rdx.prod rdz) 0
              (C.idealRec TeleChain.linkSymp (π0 ωr.2) (u₁ ωr.2) (u₂ ωr.2))
              (fun m => C.idealRun TeleChain.linkSymp (π0 ωr.2) (u₂ ωr.2) Nt m.2)
              (teleErrX C G ℓ effX ωr.1) (teleErrZ C G ℓ effZ ωr.1) m.val))
        fun ωr => jointWeight w κ' ωr.1 * ν ωr.2)
      (pushforward (fun y : Fin B → X0 × Y0 => fun m : fin => y m.val.2)
        fun y => ‖LogicalCSS.mixedAmp β bas
          (LogicalCSS.permVec (C.logicalCirc false Mx Nt) (LogicalCSS.cssVec W)) y‖ ^ 2) ≤
      ε := by
  set sel : (fin → X0 × Y0) → fin → X0 × Y0 := fun q m => LogicalCSS.selPair (bas m.val.2) (q m)
  rw [← C.logicalLaw_eq_born β hl hr Mx Mz hadj W bas fin hlive]
  rw [show (fun p : Fin B → X0 × Y0 => fun m : fin => LogicalCSS.selPair (bas m.val.2)
      (C.logicalRun TeleChain.linkXZ (fun j => (Mx j).toLinearMap.prodMap (Mz j).toLinearMap) p
        Nt m.val.2)) = sel ∘ fun p m => C.logicalRun TeleChain.linkXZ
          (fun j => (Mx j).toLinearMap.prodMap (Mz j).toLinearMap) p Nt m.val.2 from rfl,
    pushforward_comp,
    ← idealLaw_eq_logical C G (rdx.prod rdz) (fun s hs => Prod.ext (hrdx s hs) (hrdz s hs))
      TeleChain.linkXZ (TeleChain.prod_linkSymp rdx rdz hrdX hrdZ)
      (fun j => (Mx j).toLinearMap.prodMap (Mz j).toLinearMap)
      (fun j v hv => Prod.ext (hMx j v hv) (hMz j v hv)) ν π0 hπ0 u₁ u₂ hpair _ hπ fin]
  refine le_trans ?_ (h.tvDist_le C fin τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ
    G w hw κ' hκ0 hκ1 ν hν (rdx.prod rdz) (fun s hs => Prod.ext (hrdx s hs) (hrdz s hs))
    (fun _ => 0) (fun r => C.idealRec TeleChain.linkSymp (π0 r) (u₁ r) (u₂ r))
    (fun r m => C.idealRun TeleChain.linkSymp (π0 r) (u₂ r) Nt m.2) hfin)
  rw [show (fun ωr : JointSampleOf (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
            (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
            (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
              R =>
          fun m : fin => LogicalCSS.selPair (bas m.val.2)
            (teleOut H C τX τZ decS decS₁ (fun k => (G k).frame) (rdx.prod rdz) 0
              (C.idealRec TeleChain.linkSymp (π0 ωr.2) (u₁ ωr.2) (u₂ ωr.2))
              (fun m => C.idealRun TeleChain.linkSymp (π0 ωr.2) (u₂ ωr.2) Nt m.2)
              (teleErrX C G ℓ effX ωr.1) (teleErrZ C G ℓ effZ ωr.1) m.val)) =
        sel ∘ fun ωr m => teleOut H C τX τZ decS decS₁ (fun k => (G k).frame) (rdx.prod rdz) 0
              (C.idealRec TeleChain.linkSymp (π0 ωr.2) (u₁ ωr.2) (u₂ ωr.2))
              (fun m => C.idealRun TeleChain.linkSymp (π0 ωr.2) (u₂ ωr.2) Nt m.2)
              (teleErrX C G ℓ effX ωr.1) (teleErrZ C G ℓ effZ ωr.1) m.val from rfl,
    pushforward_comp]
  exact tvDist_pushforward_le sel _ _

end SingleShotCSS
