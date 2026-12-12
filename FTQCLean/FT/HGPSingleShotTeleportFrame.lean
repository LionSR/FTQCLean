/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotTeleportStep
import FTQCLean.FT.Tower.SympGateState

/-!
# Frame-level correctness of chains of teleported gates

Gottesman (`arXiv:1310.2984v3`, Sections 6–7, eqs. (28)–(29)) performs a logical gate by
teleporting a block through an ancilla pair: the data block and the first ancilla block are
measured after a transversal CNOT, and the Pauli correction of the output block is the gate's
correction `Γ` of the Bell record. This file proves, for the chains of teleported gates of
`FTQCLean/FT/HGPSingleShotTeleportStep.lean`, that outside the event bounded by
`SingleShotCSS.TeleTowerBound.teleChain` every step's decoded Bell record determines the Pauli
frame correctly.

## The argument

The failure bound controls the run in which the representative `R k` of each pair error is
injected. The pair error `A k` itself differs from `R k` by `p k = A k + R k ∈ Sp k`, and both
halves of the elements of `Sp k` have zero syndrome.

* `SingleShotCirc.measDec_add_of`, `SingleShotCirc.circFinalG_add_of`: on the engine, flips that
  add zero-syndrome data errors after every round and flip no outcome leave the decoder's
  outcomes and frame unchanged and move every decoded outcome by the added data error.
* `SingleShotBlocks.TeleChain.measDec_add_chainInj`: the errors injected by `p` along the chain
  (`TeleChain.chainInj`) are such flips; their data errors are `TeleChain.injRun`.
* `SingleShotCSS.teleChain_records_of_syndrome`: if the run with the representatives does not
  fail, the decoded Bell record of step `k` (`SingleShotCSS.sympMeasDec`) is, up to a stabilizer,
  the carried second halves `TeleChain.pairRun` on the data block plus the first half of `p k`;
  and every final read-out after the last step is the carried second halves of its block.
* `SingleShotBlocks.TeleChain.frameRun_add_defect`: a telescoping over the steps. The frame kept
  from the decoded records and the frame kept from the ideal records differ by the carried
  second halves and the carried defects (`TeleChain.defectRun`), the defect of step `k` being
  `Γ k` of the first half of `p k` plus its second half.
* `SingleShotCSS.teleChain_frame_defect_of_not_fail`: hence the run is correct at the level of
  Pauli frames up to carried defects (`SingleShotCSS.TeleFrameGoodDefect`). The predicate also
  carries errors `e0` present on the blocks at the start, supplied by towers preparing the initial
  blocks in `FTQCLean/FT/HGPSingleShotTeleportPrep.lean`. For a step that prepares a fresh
  logical state the defect need not be a stabilizer: the second half of a state stabilizer can be
  a logical operator fixing that state (Gottesman `arXiv:1310.2984v3`, Section 5).
* `SingleShotCSS.TeleFrameGoodDefect.teleFrameGood`: when `Sp k` lies in the graph subspace of
  `Γ k` (`CircuitMemory.graphStab`), the defects are stabilizers and the run is correct at the
  level of Pauli frames (`SingleShotCSS.TeleFrameGood`): every final read-out corrected by the
  kept frame equals the ideal outcome corrected by the ideal frame, up to a stabilizer.
* `SingleShotCSS.TeleTowerBound.teleFrameDefectBound`,
  `SingleShotCSS.TeleFrameDefectBound.teleFrameBound`,
  `SingleShotCSSFamily.staggered_overhead_tele_frame`: the bounds `TeleFrameDefectBound` and
  `TeleFrameBound` for chains, and the latter at overhead `η / R` for every `η > 1` with the
  Steane towers counted in space and noise.
* `SingleShotCSS.cssGate_h0_hgp`, `SingleShotCSS.cssFrame_mem_hgpSympStab`,
  `SingleShotCSS.hgpSympCheck_cssFrame`: for logical CSS gates, the hypotheses of
  `TeleFrameBound` on `Γ k`, `V k` and `Sp k` hold with the ancilla `cssGate` of the gate.

The ideal records enter as data: the decoded record is the ideal record plus the decoded error
(the Pauli-frame reading of measurement outcomes). The law of the ideal records (the Born law of
the logical circuit) and the initial state are not part of this file.

**Scope restriction (sequential steps; zero-syndrome pair halves; frame level):** the steps run one
after the other, each teleporting one block; the corrections `Γ k` are linear maps of Pauli errors
that preserve the stabilizers of `hgp H H`, and both halves of the elements of `Sp k` have zero
syndrome; for `TeleFrameGood` the corrections also preserve the zero-syndrome vectors (for a CSS
gate this asks `Lz` to preserve the `Z`-type operators commuting with the `X` stabilizers, which
`IsCSSFramePair` does not contain) and `Sp k` lies in the graph subspace of `Γ k`, and the towers
prepare only CSS ancillas (`cssState`), so gates mixing the sectors enter only through `Γ k` and an
ancilla with such `Sp k`. The statements are about error vectors and Pauli frames, not states. See
`docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset Matrix ConstantOverheadCircuit

private theorem f2_cancel {x r I P F a b : F2} (h0 : x = r + I) (hI : I = a + b) (hP : P = a)
    (hF : F = b) : x + P + F = r := by
  rw [h0, hI, hP, hF]
  clear h0 hI hP hF
  revert r a b
  decide

private theorem f2_cancel₂ {x r I P a : F2} (h0 : x = r + I) (hI : I = a) (hP : P = a) :
    x + P = r := by
  rw [h0, hI, hP, add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem f2_add_self {V : Type*} [AddCommGroup V] [Module F2 V] (v : V) : v + v = 0 := by
  rw [← two_smul F2 v, show (2 : F2) = 0 from rfl, zero_smul]

/-- `a + c + d + e = (a + b) + (c + d + b + e)` over `F2`. -/
private theorem f2_regroup {V : Type*} [AddCommGroup V] [Module F2 V] (a b c d e : V) :
    a + c + d + e = (a + b) + (c + d + b + e) := by
  calc a + c + d + e = a + c + d + e + (b + b) := by rw [f2_add_self, add_zero]
    _ = (a + b) + (c + d + b + e) := by abel

namespace SingleShotCirc

variable {κ Q : Type*} [Fintype Q] {S T : ℕ}
  (HX : Matrix κ Q F2) (τ : κ → Q → Fin S) (L : ℕ → (Q → F2) → Q → F2)

omit [Fintype Q] in
theorem roundFlip_add (x y : ExtLoc Q κ S T → F2) (q : Q) (t : Fin T) :
    roundFlip (x + y) q t = roundFlip x q t + roundFlip y q t := by
  simp only [roundFlip, Pi.add_apply, sum_add_distrib]

omit [Fintype Q] in
/-- The data with gates is additive in the flips when the gates are. -/
theorem dataG_add (hadd : ∀ t u v, L t (u + v) = L t u + L t v) (x y : ExtLoc Q κ S T → F2) :
    ∀ t, dataG L (x + y) t = dataG L x t + dataG L y t := by
  intro t
  induction t with
  | zero => simp [dataG]
  | succ t ih =>
    by_cases h : t < T
    · simp only [dataG, h, ↓reduceDIte, ih, hadd]
      funext q
      simp only [Pi.add_apply, roundFlip_add]
      ring
    · simp only [dataG, h, ↓reduceDIte, ih]

theorem bitVec_inr_add (x y : ExtLoc Q κ S T → F2) (c : κ × Fin T) :
    bitVec HX τ (x + y) (.inr c) = bitVec HX τ x (.inr c) + bitVec HX τ y (.inr c) := by
  simp only [bitVec, Pi.add_apply, sum_add_distrib, mul_add]
  ring

theorem measuredG_add_of (hadd : ∀ t u v, L t (u + v) = L t u + L t v)
    (x y : ExtLoc Q κ S T → F2) (t : Fin T) (j : κ) (hy : HX *ᵥ dataG L y (t.val + 1) = 0)
    (hb : bitVec HX τ y (.inr (j, t)) = 0) :
    measuredG HX τ L (x + y) t j = measuredG HX τ L x t j := by
  rw [measuredG_eq, measuredG_eq, dataG_add L hadd, mulVec_add, hy, add_zero, bitVec_inr_add,
    hb, add_zero]

theorem frameG_add_of (hadd : ∀ t u v, L t (u + v) = L t u + L t v)
    (decS : (κ → F2) → (κ → F2) × (Q → F2)) (x y : ExtLoc Q κ S T → F2)
    (hy : ∀ t : Fin T, HX *ᵥ dataG L y (t.val + 1) = 0)
    (hb : ∀ c : κ × Fin T, bitVec HX τ y (.inr c) = 0) :
    ∀ t, frameG HX τ L decS (x + y) t = frameG HX τ L decS x t := by
  intro t
  induction t with
  | zero => simp only [frameG]
  | succ t ih =>
    by_cases h : t < T
    · have hm : measuredG HX τ L (x + y) ⟨t, h⟩ = measuredG HX τ L x ⟨t, h⟩ :=
        funext fun j => measuredG_add_of HX τ L hadd x y ⟨t, h⟩ j (hy _) (hb _)
      simp only [frameG, h, ↓reduceDIte, ih, hm]
    · simp only [frameG, h, ↓reduceDIte, ih]

theorem circFinalG_add_of (hadd : ∀ t u v, L t (u + v) = L t u + L t v)
    (decS : (κ → F2) → (κ → F2) × (Q → F2)) (x y : ExtLoc Q κ S T → F2)
    (hy : ∀ t : Fin T, HX *ᵥ dataG L y (t.val + 1) = 0)
    (hb : ∀ c : κ × Fin T, bitVec HX τ y (.inr c) = 0) (hT : HX *ᵥ dataG L y T = 0) :
    circFinalG HX τ L decS (x + y) = circFinalG HX τ L decS x + dataG L y T := by
  unfold circFinalG
  rw [frameG_add_of HX τ L hadd decS x y hy hb, dataG_add L hadd,
    show dataG L x T + dataG L y T + frameG HX τ L decS x T =
      (dataG L x T + frameG HX τ L decS x T) + dataG L y T by abel, mulVec_add, hT, add_zero]
  abel

section Blocks

open SingleShotBlocks

variable {β κ Q : Type*} [Fintype β] [DecidableEq β] [Fintype Q] {S T : ℕ} (HX : Matrix κ Q F2)
  (τ : β × κ → β × Q → Fin S)
  (L : ℕ → (β × Q → F2) → β × Q → F2)

/-- **The decoded outcome of the transversal measurement `m`** of block `m.2` after `m.1`
rounds: its data corrected by the frame, plus the read-out flips `y`, corrected by the decoder
`decS₁` of one block. `CircNoisyMeasError` is the event that it is not a stabilizer. -/
def measDec (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (m : Fin (T + 1) × β)
    (x : ExtLoc (β × Q) (β × κ) S T → F2) (y : RLoc β Q T → F2) : Q → F2 :=
  blk (dataG L x m.1 + frameG (bdiag HX) τ L decS x m.1) m.2 + (fun q => y (m.1, (m.2, q))) +
    (decS₁ (HX *ᵥ (blk (dataG L x m.1 + frameG (bdiag HX) τ L decS x m.1) m.2 +
      fun q => y (m.1, (m.2, q))))).2

theorem circNoisyMeasError_iff_measDec (Sb : Submodule F2 (Q → F2))
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (m : Fin (T + 1) × β)
    (x : ExtLoc (β × Q) (β × κ) S T → F2) (y : RLoc β Q T → F2) :
    CircNoisyMeasError HX τ L Sb decS decS₁ m x y ↔ measDec HX τ L decS decS₁ m x y ∉ Sb :=
  Iff.rfl

/-- **A zero-syndrome injection shifts the decoded outcomes by the injected error**: if the
flips `y` add data errors of zero syndrome after every round and no outcome flips, the decoder
sees the same outcomes on `x + y` as on `x`, and the decoded outcome of `m` moves by the data
error of `y` on the measured block. -/
theorem measDec_add_of (hadd : ∀ t u v, L t (u + v) = L t u + L t v)
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (m : Fin (T + 1) × β)
    (x y : ExtLoc (β × Q) (β × κ) S T → F2) (r : RLoc β Q T → F2)
    (hy : ∀ t : Fin T, bdiag HX *ᵥ dataG L y (t.val + 1) = 0)
    (hb : ∀ c, bitVec (bdiag HX) τ y (.inr c) = 0)
    (hm : HX *ᵥ blk (dataG L y m.1) m.2 = 0) :
    measDec HX τ L decS decS₁ m (x + y) r =
      measDec HX τ L decS decS₁ m x r + blk (dataG L y m.1) m.2 := by
  have hv : blk (dataG L (x + y) m.1 + frameG (bdiag HX) τ L decS (x + y) m.1) m.2 +
      (fun q => r (m.1, (m.2, q))) =
      (blk (dataG L x m.1 + frameG (bdiag HX) τ L decS x m.1) m.2 +
        fun q => r (m.1, (m.2, q))) + blk (dataG L y m.1) m.2 := by
    rw [frameG_add_of (bdiag HX) τ L hadd decS x y hy hb, dataG_add L hadd]
    funext q
    simp only [blk, Pi.add_apply]
    ring
  unfold measDec
  rw [hv, mulVec_add, hm, add_zero]
  abel

end Blocks

end SingleShotCirc

namespace SingleShotBlocks.TeleChain

open SingleShotCirc

variable {B T Nt : ℕ} (C : TeleChain B T Nt)

section Inject
variable {Q κ : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq κ] {S : ℕ}

/-- **The flips injected by a family of pair errors** `g k` along the chain: the error `g k o`
of the qubit `o` of the pair of step `k` sits on its placement `C.pl k o`. For `g k o` the `X`
(`Z`) part of the pair error at `o`, this is the injected `X` (`Z`) error `towerInjX`
(`towerInjZ`) of the chain. -/
def chainInj (g : Fin Nt → Q ⊕ Q → F2) : ExtLoc (Fin B × Q) (Fin B × κ) S T → F2 :=
  ∑ j, fun e => ∑ o with C.pl j o = e, g j o

theorem chainInj_inl (g : Fin Nt → Q ⊕ Q → F2) (i : Fin B) (q : Q) (k : Fin (S + 1))
    (t : Fin T) :
    C.chainInj (κ := κ) g (.inl ((i, q), k, t)) =
      if k = 0 then C.injBlock (fun j q => g j (.inl q)) (fun j q => g j (.inr q)) t i q
      else 0 := by
  unfold chainInj injBlock
  rw [Finset.sum_apply, Finset.sum_apply]
  split_ifs with hk
  · subst hk
    refine sum_congr rfl fun j _ => ?_
    rw [sum_filter, Fintype.sum_sum_type]
    by_cases hr : C.start + C.period * j = t.val
    · have hr' : C.round j = t := Fin.ext hr
      simp only [pl, hr', Sum.inl.injEq, Prod.mk.injEq, Sum.elim_inl, Sum.elim_inr, id, and_true,
        hr, ↓reduceIte]
      congr 1
      · by_cases h : i = (C.gate j).anc₁
        · subst h
          simp
        · simp [h, Ne.symm h]
      · by_cases h : i = (C.gate j).anc₂
        · subst h
          simp
        · simp [h, Ne.symm h]
    · have hr' : C.round j ≠ t := fun e => hr (congrArg Fin.val e)
      simp [pl, hr', hr]
  · refine sum_eq_zero fun j _ => sum_eq_zero fun o ho => ?_
    simp only [mem_filter, pl, Sum.inl.injEq, Prod.mk.injEq] at ho
    exact absurd ho.2.2.1.symm hk

theorem chainInj_inr (g : Fin Nt → Q ⊕ Q → F2) (c : (Fin B × κ) × Fin T ⊕ Fin B × Q) :
    C.chainInj (κ := κ) (S := S) g (.inr c) = 0 := by
  unfold chainInj
  rw [Finset.sum_apply]
  refine sum_eq_zero fun j _ => sum_eq_zero fun o ho => ?_
  simp [pl] at ho

/-- The data flips of round `t` injected by the pairs are the errors `injSlice` of round `t`. -/
theorem roundFlip_chainInj (g : Fin Nt → Q ⊕ Q → F2) (iq : Fin B × Q) (t : Fin T) :
    roundFlip (C.chainInj (κ := κ) (S := S) g) iq t =
      C.injSlice (fun j q => g j (.inl q)) (fun j q => g j (.inr q)) t iq := by
  unfold roundFlip injSlice
  simp only [C.chainInj_inl, Finset.sum_ite_eq', mem_univ, ↓reduceIte]

/-- **The injected data errors with gates are the injected errors of the chain.** -/
theorem dataG_chainInj (rev : Bool) (g : Fin Nt → Q ⊕ Q → F2) :
    ∀ t ≤ T, dataG (fun s => blin (C.mat rev s)) (C.chainInj (κ := κ) (S := S) g) t =
      C.injRun rev 0 (fun j q => g j (.inl q)) (fun j q => g j (.inr q)) t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have h : t < T := ht
    rw [dataG_succ _ _ ⟨t, h⟩, ih h.le, injRun_succ]
    funext iq
    simp only [Pi.add_apply, roundFlip_chainInj]

/-- The pairs flip no outcome. -/
theorem bitVec_chainInj (HX : Matrix (Fin B × κ) (Fin B × Q) F2)
    (τ : Fin B × κ → Fin B × Q → Fin S) (g : Fin Nt → Q ⊕ Q → F2) (c : (Fin B × κ) × Fin T) :
    bitVec HX τ (C.chainInj g) (.inr c) = 0 := by
  simp only [bitVec, chainInj_inr, add_zero]
  refine sum_eq_zero fun q _ => ?_
  rw [sum_eq_zero fun k hk => ?_, mul_zero]
  rw [chainInj_inl, ite_eq_right_iff]
  intro h
  have := (mem_filter.1 hk).2
  rw [h] at this
  exact absurd this (Nat.not_lt_zero _)


section Sector

variable (Hm : Matrix κ Q F2) (τ : Fin B × κ → Fin B × Q → Fin S) (rev : Bool)
  (decS : (Fin B × κ → F2) → (Fin B × κ → F2) × (Fin B × Q → F2)) (g : Fin Nt → Q ⊕ Q → F2)

/-- The injected data errors have zero syndrome after every round. -/
theorem bdiag_mulVec_dataG_chainInj (h₁ : ∀ j, Hm *ᵥ (fun q => g j (.inl q)) = 0)
    (h₂ : ∀ j, Hm *ᵥ (fun q => g j (.inr q)) = 0) {t : ℕ} (ht : t ≤ T) :
    bdiag Hm *ᵥ dataG (fun s => blin (C.mat rev s)) (C.chainInj (κ := κ) (S := S) g) t = 0 := by
  rw [C.dataG_chainInj rev g t ht, ← mem_bker]
  exact C.injRun_mem_bker rev (bker (Fin B) Hm).zero_mem h₁ h₂ t

/-- **One sector of the chain with the pairs injected**: if both halves of every pair error have
zero syndrome, the decoded outcome of every measurement moves by the injected error of the
measured block, `injRun`. -/
theorem measDec_add_chainInj (decS₁ : (κ → F2) → (κ → F2) × (Q → F2))
    (h₁ : ∀ j, Hm *ᵥ (fun q => g j (.inl q)) = 0) (h₂ : ∀ j, Hm *ᵥ (fun q => g j (.inr q)) = 0)
    (m : Fin (T + 1) × Fin B) (x : ExtLoc (Fin B × Q) (Fin B × κ) S T → F2)
    (r : RLoc (Fin B) Q T → F2) :
    measDec Hm τ (fun s => blin (C.mat rev s)) decS decS₁ m (x + C.chainInj g) r =
      measDec Hm τ (fun s => blin (C.mat rev s)) decS decS₁ m x r +
        fun q => C.injRun rev 0 (fun j q => g j (.inl q)) (fun j q => g j (.inr q)) m.1
          (m.2, q) := by
  have hm1 : m.1.val ≤ T := Nat.lt_succ_iff.mp m.1.isLt
  have hm : Hm *ᵥ
      blk (dataG (fun s => blin (C.mat rev s)) (C.chainInj (κ := κ) (S := S) g) m.1) m.2 = 0 := by
    funext c
    have := congrFun (C.bdiag_mulVec_dataG_chainInj (S := S) Hm rev g h₁ h₂ hm1) (m.2, c)
    rwa [mulVec_bdiag] at this
  rw [measDec_add_of Hm τ _ (fun t u v => blin_add _ u v) decS decS₁ m x _ r
    (fun t => C.bdiag_mulVec_dataG_chainInj Hm rev g h₁ h₂ t.isLt) (C.bitVec_chainInj _ τ g) hm,
    C.dataG_chainInj rev g _ hm1]
  rfl

/-- **The final error of one sector of the chain with the pairs injected** moves by the injected
error after the last round. -/
theorem circFinalG_add_chainInj (h₁ : ∀ j, Hm *ᵥ (fun q => g j (.inl q)) = 0)
    (h₂ : ∀ j, Hm *ᵥ (fun q => g j (.inr q)) = 0) (x : ExtLoc (Fin B × Q) (Fin B × κ) S T → F2) :
    circFinalG (bdiag Hm) τ (fun s => blin (C.mat rev s)) decS (x + C.chainInj g) =
      circFinalG (bdiag Hm) τ (fun s => blin (C.mat rev s)) decS x +
        C.injRun rev 0 (fun j q => g j (.inl q)) (fun j q => g j (.inr q)) T := by
  rw [circFinalG_add_of (bdiag Hm) τ _ (fun t u v => blin_add _ u v) decS x _
    (fun t => C.bdiag_mulVec_dataG_chainInj Hm rev g h₁ h₂ t.isLt) (C.bitVec_chainInj _ τ g)
    (C.bdiag_mulVec_dataG_chainInj Hm rev g h₁ h₂ le_rfl), C.dataG_chainInj rev g _ le_rfl]

end Sector

end Inject

section Frame
variable {V : Type*} [AddCommGroup V] [Module F2 V]
  (lk : Fin B × Fin B → (Fin B → V) → Fin B → V)

/-- **The Pauli frame of the chain** with records `d`: step `k` writes on its output block the
correction `Γ k` of the record of step `k` plus the frame of its data block, the frame of the
data block and of the first ancilla block is cleared, the link of step `k` acts on the frames by
`lk`, and the frame starts from `F0`. -/
def frameRun (Γ : Fin Nt → V →ₗ[F2] V) (F0 : Fin B → V) (d : Fin Nt → V) : ℕ → Fin B → V :=
  C.blockRun lk F0 fun k F => Γ k (d k + F (C.gate k).data)

/-- **The propagated defect**: step `k` writes on its output block the defect `δ k` plus `Γ k` of
the propagated defect of its data block, and the link of step `k` acts by `lk`; the run starts
from zero. -/
def defectRun (Γ : Fin Nt → V →ₗ[F2] V) (δ : Fin Nt → V) : ℕ → Fin B → V :=
  C.blockRun lk 0 fun k F => δ k + Γ k (F (C.gate k).data)

/-- Defects in `Sv` propagate inside `Sv`, when the links preserve `Sv` on every block. -/
theorem defectRun_mem (Sv : Submodule F2 V)
    (hlk : ∀ e F, (∀ i, F i ∈ Sv) → ∀ i, lk e F i ∈ Sv) (Γ : Fin Nt → V →ₗ[F2] V)
    (hΓ : ∀ k, ∀ s ∈ Sv, Γ k s ∈ Sv) (δ : Fin Nt → V) (hδ : ∀ k, δ k ∈ Sv) :
    ∀ n i, C.defectRun lk Γ δ n i ∈ Sv :=
  C.blockRun_inv (· ∈ Sv) Sv.zero_mem lk hlk 0 (fun _ => Sv.zero_mem) _
    fun k _ hF => Sv.add_mem (hδ k) (hΓ k _ (hF _))

/-- A link acting additively and preserving `Sv` on every block keeps a sum of four carried
quantities in `Sv`. -/
theorem linkApply_add_mem (Sv : Submodule F2 V)
    (hadd : ∀ e F G, lk e (F + G) = lk e F + lk e G)
    (hlk : ∀ e F, (∀ i, F i ∈ Sv) → ∀ i, lk e F i ∈ Sv) (k : Fin Nt) (G₁ G₂ G₃ G₄ : Fin B → V)
    (h : ∀ i, G₁ i + G₂ i + G₃ i + G₄ i ∈ Sv) (i : Fin B) :
    C.linkApply lk k G₁ i + C.linkApply lk k G₂ i + C.linkApply lk k G₃ i +
      C.linkApply lk k G₄ i ∈ Sv := by
  rcases hl : C.link k with _ | e
  · simp only [C.linkApply_of_none _ hl]
    exact h i
  · simp only [C.linkApply_of_some _ hl]
    have := congrFun (show lk e (G₁ + G₂ + G₃ + G₄) = lk e G₁ + lk e G₂ + lk e G₃ + lk e G₄ by
      rw [hadd, hadd, hadd]) i
    simp only [Pi.add_apply] at this
    rw [← this]
    exact hlk e _ (fun j => h j) i

/-- **The frame telescoping**: let the decoded records `d k` differ from the ideal records `c k`,
up to `Sv`, by the second halves `p₂` carried to the data block plus the first half `p₁ k` of the
pair error of step `k`. Then the frames kept from `d` and from `c` differ, up to `Sv`, by the
carried second halves plus the carried defects (`defectRun`), the defect of step `k` being the
failure `Γ k (p₁ k) + p₂ k` of the pair relation. The links act additively and preserve `Sv` on
every block. When the pair relation holds the defect run lies in `Sv` (`defectRun_mem`). -/
theorem frameRun_add_defect (Sv : Submodule F2 V)
    (hadd : ∀ e F G, lk e (F + G) = lk e F + lk e G)
    (hlk : ∀ e F, (∀ i, F i ∈ Sv) → ∀ i, lk e F i ∈ Sv) (Γ : Fin Nt → V →ₗ[F2] V)
    (hΓ : ∀ k, ∀ s ∈ Sv, Γ k s ∈ Sv) (F0 : Fin B → V) (d c p₁ p₂ : Fin Nt → V)
    (hrec : ∀ k : Fin Nt,
      d k + c k + C.blockRun lk 0 (fun k _ => p₂ k) k (C.gate k).data + p₁ k ∈ Sv) :
    ∀ n i, C.frameRun lk Γ F0 d n i + C.frameRun lk Γ F0 c n i +
      C.blockRun lk 0 (fun k _ => p₂ k) n i +
      C.defectRun lk Γ (fun k => Γ k (p₁ k) + p₂ k) n i ∈ Sv := by
  intro n
  induction n with
  | zero =>
    intro i
    simp only [frameRun, defectRun, blockRun, f2_add_self, Pi.zero_apply]
    exact Sv.zero_mem
  | succ n ih =>
    intro i
    by_cases hn : n < Nt
    · simp only [frameRun, defectRun] at ih ⊢
      rw [blockRun_succ _ _ _ _ hn, blockRun_succ _ _ _ _ hn, blockRun_succ _ _ _ _ hn,
        blockRun_succ _ _ _ _ hn]
      refine C.linkApply_add_mem lk Sv hadd hlk ⟨n, hn⟩ _ _ _ _ (fun i => ?_) i
      split_ifs with h2 h01
      · have hs := hΓ ⟨n, hn⟩ _ (Sv.add_mem (hrec ⟨n, hn⟩) (ih (C.gate ⟨n, hn⟩).data))
        convert hs using 1
        simp only [map_add]
        rw [← sub_eq_zero]
        abel_nf
        simp [two_zsmul, f2_add_self]
      · simp only [add_zero, Sv.zero_mem]
      · exact ih i
    · simp only [frameRun, defectRun, blockRun, hn, dite_false] at ih ⊢
      exact ih i

end Frame

/-- The links preserve the stabilizers of a direct sum on every block. -/
theorem linkSymp_mem_sumStab {Q : Type*} (Sx Sz : Submodule F2 (Q → F2)) (e : Fin B × Fin B)
    (F : Fin B → Q ⊕ Q → F2) (hF : ∀ i, F i ∈ CircuitMemory.sumStab Sx Sz) (i : Fin B) :
    linkSymp e F i ∈ CircuitMemory.sumStab Sx Sz :=
  ⟨linkAdd_inv (· ∈ Sx) (fun _ _ => Sx.add_mem) false e (fun j => F j ∘ Sum.inl)
      (fun j => (hF j).1) i,
    linkAdd_inv (· ∈ Sz) (fun _ _ => Sz.add_mem) true e (fun j => F j ∘ Sum.inr)
      (fun j => (hF j).2) i⟩

end SingleShotBlocks.TeleChain

namespace CircuitMemory

variable {Q E : Type*} [Fintype Q] [DecidableEq E]

theorem pairInjX_add (pl : Q ⊕ Q → E) (v w : (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) :
    pairInjX pl (v + w) = pairInjX pl v + pairInjX pl w := by
  funext e
  simp only [pairInjX, Pi.add_apply, sum_add_distrib]

theorem pairInjZ_add (pl : Q ⊕ Q → E) (v w : (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) :
    pairInjZ pl (v + w) = pairInjZ pl v + pairInjZ pl w := by
  funext e
  simp only [pairInjZ, Pi.add_apply, sum_add_distrib]

/-- A family of injected `X` errors splits along `A = R + (A + R)`. -/
theorem sum_pairInjX_eq_add {N : ℕ} (pl : Fin N → Q ⊕ Q → E)
    (A R : Fin N → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) :
    ∑ j, pairInjX (pl j) (A j) = ∑ j, pairInjX (pl j) (R j) + ∑ j, pairInjX (pl j) (A j + R j) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← pairInjX_add, add_comm (A j), ← add_assoc, f2_add_self, zero_add]

/-- A family of injected `Z` errors splits along `A = R + (A + R)`. -/
theorem sum_pairInjZ_eq_add {N : ℕ} (pl : Fin N → Q ⊕ Q → E)
    (A R : Fin N → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) :
    ∑ j, pairInjZ (pl j) (A j) = ∑ j, pairInjZ (pl j) (R j) + ∑ j, pairInjZ (pl j) (A j + R j) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← pairInjZ_add, add_comm (A j), ← add_assoc, f2_add_self, zero_add]

end CircuitMemory

namespace SingleShotCSS

open Relation SingleShot SingleShotPerc SingleShotCirc SingleShotBlocks HGPSSF CircuitMemory
  ConstantOverheadJointNoise SmallSetFlip FTQCLean FTQCLean.Tower ExtractionSchedule
  SingleShotSpace

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The `Z` stabilizers of `hgp H H` have zero `X` syndrome. -/
theorem hgpHZ_mulVec_of_mem_stabZ (H : Matrix κ ι F2) {z : Qb κ ι → F2} (hz : z ∈ stabZ H) :
    hgpHZ H H *ᵥ z = 0 := by
  have hle : stabZ H ≤ LinearMap.ker (hgpHZ H H).mulVecLin := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply]
    funext c
    have := congrFun (congrFun (hgpHX_mul_hgpHZ_transpose H H) g) c
    simpa [mul_apply, mulVec, dotProduct, mul_comm] using this
  exact hle hz

/-- **The checks of both sectors of `hgp H H` on Pauli errors**: `hgpHX` on the `X` part and
`hgpHZ` on the `Z` part. -/
abbrev hgpSympCheck (H : Matrix κ ι F2) :
    Matrix ((κ × ι) ⊕ (ι × κ)) (Qb κ ι ⊕ Qb κ ι) F2 :=
  sumCheck (hgpHX H H) (hgpHZ H H)

/-- **The stabilizers of `hgp H H` on Pauli errors**: `stab H` on the `X` part and `stabZ H` on
the `Z` part. -/
abbrev hgpSympStab (H : Matrix κ ι F2) : Submodule F2 (Symp (Qb κ ι) F2) :=
  sumStab (stab H) (stabZ H)

theorem hgpSympCheck_mulVec_of_mem (H : Matrix κ ι F2) {s : Symp (Qb κ ι) F2}
    (hs : s ∈ hgpSympStab H) : hgpSympCheck H *ᵥ s = 0 := by
  have h1 : s ∘ Sum.inl ∈ stab H := hs.1
  have h2 : s ∘ Sum.inr ∈ stabZ H := hs.2
  rw [sumCheck_mulVec, hgpHX_mulVec_of_mem_stab h1, hgpHZ_mulVec_of_mem_stabZ H h2,
    Sum.elim_zero_zero]

theorem hgpHX_mulVec_x_of_hgpSympCheck {H : Matrix κ ι F2} {v : Symp (Qb κ ι) F2}
    (hv : hgpSympCheck H *ᵥ v = 0) : hgpHX H H *ᵥ (v ∘ Sum.inl) = 0 := by
  funext c
  have := congrFun hv (.inl c)
  rwa [sumCheck_mulVec] at this

theorem hgpHZ_mulVec_z_of_hgpSympCheck {H : Matrix κ ι F2} {v : Symp (Qb κ ι) F2}
    (hv : hgpSympCheck H *ᵥ v = 0) : hgpHZ H H *ᵥ (v ∘ Sum.inr) = 0 := by
  funext c
  have := congrFun hv (.inr c)
  rwa [sumCheck_mulVec] at this

variable {S T B Nt : ℕ}

/-- The decoder of the `Z` sector of the blocks: `decS` relabelled. -/
abbrev zDecS (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)) :
    (Fin B × (ι × κ) → F2) → (Fin B × (ι × κ) → F2) × (Fin B × Qb κ ι → F2) :=
  decR (Equiv.prodCongr (Equiv.refl (Fin B)) (Equiv.prodComm _ _))
    (Equiv.prodCongr (Equiv.refl (Fin B)) (hgpSwapEquiv _ _ _ _)) decS

/-- The decoder of one block in the `Z` sector: `decS₁` relabelled. -/
abbrev zDecS₁ (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) :
    (ι × κ → F2) → (ι × κ → F2) × (Qb κ ι → F2) :=
  decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS₁

/-- **The decoded Pauli outcome of two transversal measurements of a chain**: the `X` part is the
decoded outcome of `mX` in the sector of `X` errors, the `Z` part that of `mZ` in the sector of
`Z` errors. For the Bell measurement of step `k` (Gottesman `arXiv:1310.2984v3`, Section 6)
`mX` is the first ancilla block and `mZ` the data block after the CNOT; for a final read-out both
are the read block. The sector of `Z` errors sees the transposed gate steps
(`TeleChain.mat_transpose`). -/
def sympMeasDec (H : Matrix κ ι F2) (C : TeleChain B T Nt)
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T) (b : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T)
    (mX mZ : Fin (T + 1) × Fin B) : Symp (Qb κ ι) F2 :=
  Sum.elim (measDec (hgpHX H H) τX (fun s => blin (C.mat false s)) decS decS₁ mX a.1 a.2)
    (measDec (hgpHZ H H) τZ (fun s => blin (C.mat true s)) (zDecS decS) (zDecS₁ decS₁) mZ
      b.1 b.2)

/-- **The pair errors carried along the chain**: the second halves of the pair errors `p k`,
written on the output block of step `k` and cleared with the data block and the first ancilla
block. -/
def _root_.SingleShotBlocks.TeleChain.pairRun (C : TeleChain B T Nt)
    (p : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) : ℕ → Fin B → Symp (Qb κ ι) F2 :=
  C.blockRun TeleChain.linkSymp 0 fun k _ => sndBlock (p k)

/-- **The decoded records of a run of the chain, from zero syndromes of the pair errors.** Let
the pair errors `A k` differ from the representatives `R k` by vectors `A k + R k` both of whose
halves have zero syndrome. If the block circuit with the representatives injected does not fail,
then the decoded Bell record of step `k` is, up to a stabilizer, the carried second halves
`pairRun` on the data block plus the first half of `A k + R k`, and every final read-out after
the last step is the carried second halves of its block. No relation between the two halves is
used. -/
theorem teleChain_records_of_syndrome (H : Matrix κ ι F2) (C : TeleChain B T Nt)
    (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (xX : ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T → F2)
    (rX : RLoc (Fin B) (Qb κ ι) T → F2)
    (xZ : ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T → F2)
    (rZ : RLoc (Fin B) (Qb κ ι) T → F2)
    (A R : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (hfst : ∀ k, hgpSympCheck H *ᵥ fstBlock (A k + R k) = 0)
    (hsnd : ∀ k, hgpSympCheck H *ᵥ sndBlock (A k + R k) = 0)
    (hfail : ¬ BlockCircFail H τX τZ (C.mat false) (C.meas ∪ fin) decS decS₁
      (xX + ∑ j, pairInjX (C.pl j) (R j), rX) (xZ + ∑ j, pairInjZ (C.pl j) (R j), rZ)) :
    (∀ k : Fin Nt, sympMeasDec H C τX τZ decS decS₁
        (xX + ∑ j, pairInjX (C.pl j) (A j), rX) (xZ + ∑ j, pairInjZ (C.pl j) (A j), rZ)
        (C.measTime k, (C.gate k).anc₁) (C.measTime k, (C.gate k).data) +
        C.pairRun (fun j => A j + R j) k (C.gate k).data + fstBlock (A k + R k) ∈
          hgpSympStab H) ∧
    ∀ m ∈ fin, C.start + C.period * Nt ≤ m.1 → sympMeasDec H C τX τZ decS decS₁
        (xX + ∑ j, pairInjX (C.pl j) (A j), rX) (xZ + ∑ j, pairInjZ (C.pl j) (A j), rZ) m m +
        C.pairRun (fun j => A j + R j) Nt m.2 ∈ hgpSympStab H := by
  have hdX : (∑ j, pairInjX (C.pl j) (A j) : ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T → F2) =
      ∑ j, pairInjX (C.pl j) (R j) + C.chainInj (fun j o => (A j + R j) (xCoord o)) := by
    rw [sum_pairInjX_eq_add _ A R]
    rfl
  have hdZ : (∑ j, pairInjZ (C.pl j) (A j) : ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T → F2) =
      ∑ j, pairInjZ (C.pl j) (R j) + C.chainInj (fun j o => (A j + R j) (zCoord o)) := by
    rw [sum_pairInjZ_eq_add _ A R]
    rfl
  have hLZ : (fun s => blin (C.mat false s)ᵀ : ℕ → (Fin B × Qb κ ι → F2) → Fin B × Qb κ ι → F2) =
      fun s => blin (C.mat true s) := funext fun s => by rw [C.mat_transpose]
  have hNX : ∀ m ∈ C.meas ∪ fin, measDec (hgpHX H H) τX (fun s => blin (C.mat false s)) decS
      decS₁ m (xX + ∑ j, pairInjX (C.pl j) (R j)) rX ∈ stab H :=
    fun m hm => not_not.1 fun h => hfail (Or.inl (Or.inr ⟨m, hm, h⟩))
  have hNZ : ∀ m ∈ C.meas ∪ fin, measDec (hgpHZ H H) τZ (fun s => blin (C.mat true s))
      (zDecS decS) (zDecS₁ decS₁) m (xZ + ∑ j, pairInjZ (C.pl j) (R j)) rZ ∈ stabZ H :=
    fun m hm => by
      rw [← hLZ]
      exact not_not.1 fun h => hfail (Or.inr (Or.inr ⟨m, hm, h⟩))
  have hX : ∀ m, measDec (hgpHX H H) τX (fun s => blin (C.mat false s)) decS decS₁ m
      (xX + ∑ j, pairInjX (C.pl j) (A j)) rX =
      measDec (hgpHX H H) τX (fun s => blin (C.mat false s)) decS decS₁ m
        (xX + ∑ j, pairInjX (C.pl j) (R j)) rX + fun q => C.injRun false 0
          (fun j q => (A j + R j) (xCoord (.inl q))) (fun j q => (A j + R j) (xCoord (.inr q)))
          m.1 (m.2, q) := fun m => by
    rw [hdX, ← add_assoc]
    exact C.measDec_add_chainInj (hgpHX H H) τX false decS (fun j o => (A j + R j) (xCoord o))
      decS₁
      (fun j => hgpHX_mulVec_x_of_hgpSympCheck (hfst j))
      (fun j => hgpHX_mulVec_x_of_hgpSympCheck (hsnd j)) m _ rX
  have hZ : ∀ m, measDec (hgpHZ H H) τZ (fun s => blin (C.mat true s)) (zDecS decS)
      (zDecS₁ decS₁) m (xZ + ∑ j, pairInjZ (C.pl j) (A j)) rZ =
      measDec (hgpHZ H H) τZ (fun s => blin (C.mat true s)) (zDecS decS) (zDecS₁ decS₁) m
        (xZ + ∑ j, pairInjZ (C.pl j) (R j)) rZ + fun q => C.injRun true 0
          (fun j q => (A j + R j) (zCoord (.inl q))) (fun j q => (A j + R j) (zCoord (.inr q)))
          m.1 (m.2, q) := fun m => by
    rw [hdZ, ← add_assoc]
    exact C.measDec_add_chainInj (hgpHZ H H) τZ true (zDecS decS)
      (fun j o => (A j + R j) (zCoord o)) (zDecS₁ decS₁)
      (fun j => hgpHZ_mulVec_z_of_hgpSympCheck (hfst j))
      (fun j => hgpHZ_mulVec_z_of_hgpSympCheck (hsnd j)) m _ rZ
  have huX : ∀ n i q, C.pairRun (fun j => A j + R j) n i (.inl q) =
      C.blockRun (TeleChain.linkAdd false) 0 (fun k _ q => (A k + R k) (xCoord (.inr q))) n i
        q :=
    fun n i q => congrFun (C.blockRun_map (fun v : Symp (Qb κ ι) F2 => v ∘ Sum.inl) rfl
      TeleChain.linkSymp (TeleChain.linkAdd false) (fun e F i => TeleChain.linkSymp_inl e F i)
      0
      (fun k => sndBlock (A k + R k)) n i) q
  have huZ : ∀ n i q, C.pairRun (fun j => A j + R j) n i (.inr q) =
      C.blockRun (TeleChain.linkAdd true) 0 (fun k _ q => (A k + R k) (zCoord (.inr q))) n i
        q :=
    fun n i q => congrFun (C.blockRun_map (fun v : Symp (Qb κ ι) F2 => v ∘ Sum.inr) rfl
      TeleChain.linkSymp (TeleChain.linkAdd true) (fun e F i => TeleChain.linkSymp_inr e F i)
      0
      (fun k => sndBlock (A k + R k)) n i) q
  refine ⟨fun k => ?_, fun m hm hT => ?_⟩
  · have tX : ∀ q, C.injRun false 0 (fun j q => (A j + R j) (xCoord (.inl q)))
        (fun j q => (A j + R j) (xCoord (.inr q))) (C.measTime k) ((C.gate k).anc₁, q) =
        C.blockRun (TeleChain.linkAdd false) 0 (fun k _ q => (A k + R k) (xCoord (.inr q))) k
          (C.gate k).data q +
          (A k + R k) (xCoord (.inl q)) := C.injRun_measTime_tgt false 0 _ _ k
    have tZ : ∀ q, C.injRun true 0 (fun j q => (A j + R j) (zCoord (.inl q)))
        (fun j q => (A j + R j) (zCoord (.inr q))) (C.measTime k) ((C.gate k).data, q) =
        C.blockRun (TeleChain.linkAdd true) 0 (fun k _ q => (A k + R k) (zCoord (.inr q))) k
          (C.gate k).data q +
          (A k + R k) (zCoord (.inl q)) := C.injRun_measTime_tgt true 0 _ _ k
    have key : sympMeasDec H C τX τZ decS decS₁
        (xX + ∑ j, pairInjX (C.pl j) (A j), rX) (xZ + ∑ j, pairInjZ (C.pl j) (A j), rZ)
        (C.measTime k, (C.gate k).anc₁) (C.measTime k, (C.gate k).data) +
        C.pairRun (fun j => A j + R j) k (C.gate k).data + fstBlock (A k + R k) =
        Sum.elim (measDec (hgpHX H H) τX (fun s => blin (C.mat false s)) decS decS₁
          (C.measTime k, (C.gate k).anc₁) (xX + ∑ j, pairInjX (C.pl j) (R j)) rX)
          (measDec (hgpHZ H H) τZ (fun s => blin (C.mat true s)) (zDecS decS) (zDecS₁ decS₁)
          (C.measTime k, (C.gate k).data) (xZ + ∑ j, pairInjZ (C.pl j) (R j)) rZ) := by
      funext c
      rcases c with q | q
      · rw [Pi.add_apply, Pi.add_apply, sympMeasDec, Sum.elim_inl, Sum.elim_inl]
        exact f2_cancel (congrFun (hX _) q) (tX q) (huX _ _ q) rfl
      · rw [Pi.add_apply, Pi.add_apply, sympMeasDec, Sum.elim_inr, Sum.elim_inr]
        exact f2_cancel (congrFun (hZ _) q) (tZ q) (huZ _ _ q) rfl
    rw [key, sumElim_mem_sumStab]
    exact ⟨hNX _ (mem_union_left _ (C.mem_meas_anc₁ k)),
      hNZ _ (mem_union_left _ (C.mem_meas_data k))⟩
  · have key : sympMeasDec H C τX τZ decS decS₁
        (xX + ∑ j, pairInjX (C.pl j) (A j), rX) (xZ + ∑ j, pairInjZ (C.pl j) (A j), rZ) m m +
        C.pairRun (fun j => A j + R j) Nt m.2 =
        Sum.elim (measDec (hgpHX H H) τX (fun s => blin (C.mat false s)) decS decS₁ m
          (xX + ∑ j, pairInjX (C.pl j) (R j)) rX)
          (measDec (hgpHZ H H) τZ (fun s => blin (C.mat true s)) (zDecS decS) (zDecS₁ decS₁) m
          (xZ + ∑ j, pairInjZ (C.pl j) (R j)) rZ) := by
      funext c
      rcases c with q | q
      · rw [Pi.add_apply, sympMeasDec, Sum.elim_inl, Sum.elim_inl]
        exact f2_cancel₂ (congrFun (hX _) q) (C.injRun_of_le false 0 _ _ _ hT _ q) (huX _ _ q)
      · rw [Pi.add_apply, sympMeasDec, Sum.elim_inr, Sum.elim_inr]
        exact f2_cancel₂ (congrFun (hZ _) q) (C.injRun_of_le true 0 _ _ _ hT _ q) (huZ _ _ q)
    rw [key, sumElim_mem_sumStab]
    exact ⟨hNX _ (mem_union_right _ hm), hNZ _ (mem_union_right _ hm)⟩

/-- **A run of the chain is correct at the level of Pauli frames.** For every choice of ideal Bell
records `c` and initial frame `F0`: the frame kept from the decoded records (the ideal records
plus the decoded Bell outcomes `sympMeasDec` of the run) and the frame kept from the ideal records
differ on every block, after every step, by the carried pair errors `pairRun p` up to a
stabilizer; and the decoded outcome of every final read-out after the last step, corrected by the
kept frame, equals the ideal correction up to a stabilizer. The Pauli correction of step `k` is
`Γ k` of the record plus the frame of the data block (Gottesman `arXiv:1310.2984v3`, Section 6,
eqs. (28)–(29)). -/
def TeleFrameGood (H : Matrix κ ι F2) (C : TeleChain B T Nt) (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T) (b : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T)
    (p : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) : Prop :=
  ∀ (c : Fin Nt → Symp (Qb κ ι) F2) (F0 : Fin B → Symp (Qb κ ι) F2),
    (∀ n i, C.frameRun TeleChain.linkSymp Γ F0
        (c + fun k => sympMeasDec H C τX τZ decS decS₁ a b
        (C.measTime k, (C.gate k).anc₁) (C.measTime k, (C.gate k).data)) n i +
      C.frameRun TeleChain.linkSymp Γ F0 c n i + C.pairRun p n i ∈ hgpSympStab H) ∧
    ∀ m ∈ fin, C.start + C.period * Nt ≤ m.1 → sympMeasDec H C τX τZ decS decS₁ a b m m +
      C.frameRun TeleChain.linkSymp Γ F0
        (c + fun k => sympMeasDec H C τX τZ decS decS₁ a b
        (C.measTime k, (C.gate k).anc₁) (C.measTime k, (C.gate k).data)) Nt m.2 +
      C.frameRun TeleChain.linkSymp Γ F0 c Nt m.2 ∈ hgpSympStab H

/-- **A run of the chain is correct at the level of Pauli frames up to carried defects.** For
the pair errors `p k` relative to their representatives and errors `e0` on the blocks at the
start: for every choice of ideal Bell records `c` and initial frame `F0`, the frame kept from the
decoded records and the frame kept from the ideal records differ, on every block after every
step, by the carried second halves of `p` and the initial errors
(`blockRun linkSymp e0 fun k _ => sndBlock (p k)`) plus the carried defects, up to a stabilizer;
and the decoded outcome of every final read-out after the last step, corrected by the kept frame,
equals the ideal correction plus the carried defects of its block, up to a stabilizer. The defect of
step `k` is `Γ k (fstBlock (p k)) + sndBlock (p k)`, the failure of the pair relation; the
carried defects start from `e0` and step `k` writes on its output block its defect plus `Γ k` of
the carried defect of its data block (Gottesman `arXiv:1310.2984v3`, Section 5 and Section 6,
eqs. (28)–(29)). With `e0 = 0` and defects in the stabilizers this is `TeleFrameGood`
(`TeleFrameGoodDefect.teleFrameGood`). -/
def TeleFrameGoodDefect (H : Matrix κ ι F2) (C : TeleChain B T Nt)
    (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T) (b : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T)
    (p : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (e0 : Fin B → Symp (Qb κ ι) F2) : Prop :=
  ∀ (c : Fin Nt → Symp (Qb κ ι) F2) (F0 : Fin B → Symp (Qb κ ι) F2),
    (∀ n i, C.frameRun TeleChain.linkSymp Γ F0
        (c + fun k => sympMeasDec H C τX τZ decS decS₁ a b
        (C.measTime k, (C.gate k).anc₁) (C.measTime k, (C.gate k).data)) n i +
      C.frameRun TeleChain.linkSymp Γ F0 c n i +
      C.blockRun TeleChain.linkSymp e0 (fun k _ => sndBlock (p k)) n i +
      C.blockRun TeleChain.linkSymp e0 (fun k F => Γ k (fstBlock (p k)) + sndBlock (p k) +
        Γ k (F (C.gate k).data)) n i ∈ hgpSympStab H) ∧
    ∀ m ∈ fin, C.start + C.period * Nt ≤ m.1 → sympMeasDec H C τX τZ decS decS₁ a b m m +
      C.frameRun TeleChain.linkSymp Γ F0
        (c + fun k => sympMeasDec H C τX τZ decS decS₁ a b
        (C.measTime k, (C.gate k).anc₁) (C.measTime k, (C.gate k).data)) Nt m.2 +
      C.frameRun TeleChain.linkSymp Γ F0 c Nt m.2 +
      C.blockRun TeleChain.linkSymp e0 (fun k F => Γ k (fstBlock (p k)) + sndBlock (p k) +
        Γ k (F (C.gate k).data)) Nt m.2 ∈ hgpSympStab H

/-- **Frame-level correctness of one run of a chain up to carried defects** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, Section 5 and Section 6, eqs. (28)–(29)). Let the corrections
`Γ k` preserve the stabilizers of `hgp H H`, and let the pair errors `A k` differ from the
representatives `R k` by elements of subspaces `Sp k` both halves of whose elements have zero
syndrome. If the block circuit with the representatives injected does not fail, the run with the
pair errors `A k` injected is correct at the level of Pauli frames up to the carried defects
(`TeleFrameGoodDefect`, with no initial errors). No relation between the halves of `Sp k` and
`Γ k` is assumed. -/
theorem teleChain_frame_defect_of_not_fail (H : Matrix κ ι F2) (C : TeleChain B T Nt)
    (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H)
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp : ∀ k, ∀ v ∈ Sp k,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (xX : ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T → F2)
    (rX : RLoc (Fin B) (Qb κ ι) T → F2)
    (xZ : ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T → F2)
    (rZ : RLoc (Fin B) (Qb κ ι) T → F2)
    (A R : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) (hAR : ∀ k, A k + R k ∈ Sp k)
    (hfail : ¬ BlockCircFail H τX τZ (C.mat false) (C.meas ∪ fin) decS decS₁
      (xX + ∑ j, pairInjX (C.pl j) (R j), rX) (xZ + ∑ j, pairInjZ (C.pl j) (R j), rZ)) :
    TeleFrameGoodDefect H C fin τX τZ decS decS₁ Γ (xX + ∑ j, pairInjX (C.pl j) (A j), rX)
      (xZ + ∑ j, pairInjZ (C.pl j) (A j), rZ) (fun j => A j + R j) 0 := by
  obtain ⟨h1, h2⟩ := teleChain_records_of_syndrome H C fin τX τZ decS decS₁ xX rX xZ rZ A R
    (fun k => (hSp k _ (hAR k)).1) (fun k => (hSp k _ (hAR k)).2) hfail
  intro c F0
  have hfr := C.frameRun_add_defect TeleChain.linkSymp (hgpSympStab H) TeleChain.linkSymp_add
    (TeleChain.linkSymp_mem_sumStab _ _) Γ hΓS F0
    (c + fun k => sympMeasDec H C τX τZ decS decS₁ (xX + ∑ j, pairInjX (C.pl j) (A j), rX)
      (xZ + ∑ j, pairInjZ (C.pl j) (A j), rZ) (C.measTime k, (C.gate k).anc₁)
      (C.measTime k, (C.gate k).data)) c (fun k => fstBlock (A k + R k))
    (fun k => sndBlock (A k + R k)) (fun k => by
      rw [Pi.add_apply, add_comm (c k), add_assoc _ (c k) (c k), f2_add_self, add_zero]
      exact h1 k)
  refine ⟨hfr, fun m hm hT => ?_⟩
  have hs := (hgpSympStab H).add_mem (h2 m hm hT) (hfr Nt m.2)
  convert hs using 1
  exact f2_regroup _ _ _ _ _

/-- **With the pair relation, correctness up to carried defects is frame-level correctness**: if
the defects `Γ k (fstBlock (p k)) + sndBlock (p k)` are stabilizers and there are no initial
errors, the carried defects are stabilizers (`TeleChain.defectRun_mem`) and
`TeleFrameGoodDefect` gives `TeleFrameGood`. -/
theorem TeleFrameGoodDefect.teleFrameGood {H : Matrix κ ι F2} {C : TeleChain B T Nt}
    {fin : Finset (Fin (T + 1) × Fin B)}
    {τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S}
    {τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S}
    {decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)}
    {decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)}
    {Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2}
    (hΓS : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H)
    {a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T} {b : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T}
    {p : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2}
    (h : TeleFrameGoodDefect H C fin τX τZ decS decS₁ Γ a b p 0)
    (hpair : ∀ k, Γ k (fstBlock (p k)) + sndBlock (p k) ∈ hgpSympStab H) :
    TeleFrameGood H C fin τX τZ decS decS₁ Γ a b p := by
  have hD := C.defectRun_mem TeleChain.linkSymp (hgpSympStab H)
    (TeleChain.linkSymp_mem_sumStab _ _) Γ hΓS _ hpair
  intro c F0
  obtain ⟨h1, h2⟩ := h c F0
  exact ⟨fun n i => ((hgpSympStab H).add_mem_iff_left (hD n i)).1 (h1 n i),
    fun m hm hT => ((hgpSympStab H).add_mem_iff_left (hD Nt m.2)).1 (h2 m hm hT)⟩


/-! ### Logical CSS gates -/

theorem hgpHZ_mul_hgpHX_transpose (H : Matrix κ ι F2) : hgpHZ H H * (hgpHX H H)ᵀ = 0 := by
  have := congrArg transpose (hgpHX_mul_hgpHZ_transpose H H)
  rwa [transpose_mul, transpose_transpose, transpose_zero] at this

/-- **The CSS code of `hgp H H` in the naming of the sectors of the engine**: its `X` stabilizers
are `stab H` (the rows of `hgpHZ H H`, the stabilizers of the sector of `X` errors) and its `Z`
stabilizers `stabZ H` (the rows of `hgpHX H H`). Its symplectic checks and stabilizers are
`hgpSympCheck H` and `hgpSympStab H`. -/
def hgpEngineCode (H : Matrix κ ι F2) : CSSCode (Qb κ ι) :=
  CSSCode.ofCheck (hgpHZ H H) (hgpHX H H) (hgpHZ_mul_hgpHX_transpose H)

theorem hgpHZ_mulVec_eq_zero_iff_mem_dual (H : Matrix κ ι F2) (z : Qb κ ι → F2) :
    hgpHZ H H *ᵥ z = 0 ↔ z ∈ (hgpEngineCode H).C_X.dual := by
  rw [hgpEngineCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]

theorem hgpHX_mulVec_eq_zero_iff_mem_dual (H : Matrix κ ι F2) (x : Qb κ ι → F2) :
    hgpHX H H *ᵥ x = 0 ↔ x ∈ (hgpEngineCode H).C_Z.dual := by
  rw [hgpEngineCode, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]

/-- The correction of a logical CSS gate preserves the stabilizers of `hgp H H`. -/
theorem cssFrame_mem_hgpSympStab {H : Matrix κ ι F2} {Lx Lz : (Qb κ ι → F2) →ₗ[F2] (Qb κ ι → F2)}
    (hL : IsCSSFramePair (hgpEngineCode H) Lx Lz) :
    ∀ v ∈ hgpSympStab H, cssFrame Lx Lz v ∈ hgpSympStab H :=
  cssFrame_mem_sympStab hL

/-- The correction of a logical CSS gate preserves the vectors of zero syndrome of `hgp H H` when
`Lz` maps `Z`-type operators commuting with the `X` stabilizers to such operators. -/
theorem hgpSympCheck_cssFrame {H : Matrix κ ι F2} {Lx Lz : (Qb κ ι → F2) →ₗ[F2] (Qb κ ι → F2)}
    (hL : IsCSSFramePair (hgpEngineCode H) Lx Lz)
    (hLz : ∀ a ∈ (hgpEngineCode H).C_X.dual, Lz a ∈ (hgpEngineCode H).C_X.dual)
    (v : Symp (Qb κ ι) F2) (hv : hgpSympCheck H *ᵥ v = 0) :
    hgpSympCheck H *ᵥ cssFrame Lx Lz v = 0 := by
  have hx := (hgpHX_mulVec_eq_zero_iff_mem_dual H _).2
    (hL.x_log _ ((hgpHX_mulVec_eq_zero_iff_mem_dual H _).1 (hgpHX_mulVec_x_of_hgpSympCheck hv)))
  have hz := (hgpHZ_mulVec_eq_zero_iff_mem_dual H _).2
    (hLz _ ((hgpHZ_mulVec_eq_zero_iff_mem_dual H _).1 (hgpHZ_mulVec_z_of_hgpSympCheck hv)))
  rw [sumCheck_mulVec]
  exact (congrArg₂ Sum.elim hx hz).trans Sum.elim_zero_zero

theorem hgpEngineCode_sympStab (H : Matrix κ ι F2) :
    (hgpEngineCode H).sympStab = hgpSympStab H :=
  rfl

omit [Fintype κ] [Fintype ι] in
theorem sympCheck_hgp (H : Matrix κ ι F2) :
    CSSCode.sympCheck (hgpHZ H H) (hgpHX H H) = hgpSympCheck H :=
  rfl

/-- **The ancilla pair of a logical CSS gate prepared by its Steane tower propagates its `Z`-type
input errors into the graph subspace of the correction** (`cssGate_h0_symp` for the CSS code of
`hgp H H`): the hypothesis on `V k` and `Sp k` of `TeleFrameBound`, for
`V k = (graphStab (hgpHZ H H) (stabZ H) (Lz k)).dual` (the ancilla `cssGate`) and
`Sp k = graphStab (hgpSympCheck H) (hgpSympStab H) (cssFrame (Lx k) (Lz k))`
(`hgpEngineCode_sympStab`, `sympCheck_hgp`). -/
theorem cssGate_h0_hgp {H : Matrix κ ι F2} {Lx Lz : (Qb κ ι → F2) →ₗ[F2] (Qb κ ι → F2)}
    (hL : IsCSSFramePair (hgpEngineCode H) Lx Lz) :
    ∀ v : Symp (cssGate (hgpHZ H H) (hgpEngineCode H).C_Z Lz).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (cssGate (hgpHZ H H) (hgpEngineCode H).C_Z Lz).out
        ((cssGate (hgpHZ H H) (hgpEngineCode H).C_Z Lz).circ.frag.outFrame v 0)) ∈
        graphStab (CSSCode.sympCheck (hgpHZ H H) (hgpHX H H)) (hgpEngineCode H).sympStab
          (cssFrame Lx Lz) :=
  cssGate_h0_symp (hgpEngineCode H) (hgpHZ_mulVec_eq_zero_iff_mem_dual H)
    (hgpHX_mulVec_eq_zero_iff_mem_dual H) hL

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The frame-level bound for chains of teleported gates** (Gottesman `arXiv:1310.2984v3`,
Theorem `thm:main` and Sections 6–7, eqs. (28)–(29)). For every chain `C` of `Nt` teleported
gates on `B` blocks of `hgp H H` with `T` rounds, every set `fin` of final read-outs, all
schedules and stopped decoders, every physical circuit `Λ` with spreads of sizes at most `s` and
multiplicities at most `K'`, all corrections `Γ k` preserving the stabilizers and the
zero-syndrome vectors, all CSS states `V k` on two blocks prepared in Steane towers of level `ℓ`
whose `Z`-type input errors propagate into subspaces `Sp k` of the graph subspaces of `Γ k`,
every law `w` local stochastic of rate `p` and every adversary `κ'`: with the ancilla pairs placed
by the chain (`TeleChain.pl`) and their residual errors injected, the probability that the run
is not correct at the level of Pauli frames (`TeleFrameGood`, with the pair errors relative to
their representatives) is at most `ε`. -/
def TeleFrameBound (H : Matrix κ ι F2) (S T B s K' ℓ Nt : ℕ) (p ε : ℝ) : Prop :=
  ∀ (C : TeleChain B T Nt) (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
  ∀ (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T)),
    (∀ l, #(effX l) ≤ s) → (∀ l, #(effZ l) ≤ s) →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') →
  ∀ (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2),
    (∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H) →
    (∀ k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γ k v = 0) →
  ∀ (V : Fin Nt → LinearCode F2 (Qb κ ι ⊕ Qb κ ι))
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)),
    (∀ k, Sp k ≤ graphStab (hgpSympCheck H) (hgpSympStab H) (Γ k)) →
    (∀ k, ∀ v : Symp (cssState (V k)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (cssState (V k)).out ((cssState (V k)).circ.frag.outFrame v 0)) ∈
        Sp k) →
  ∀ (w : Finset (JointLoc (steaneTowers (fun k => cssState (V k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ), IsLocalStochastic w (fun _ => p) →
  ∀ (κ' : Finset (JointLoc (steaneTowers (fun k => cssState (V k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (steaneTowers (fun k => cssState (V k)) fun _ => ℓ) → ℝ),
    (∀ Ψ x, 0 ≤ κ' Ψ x) → (∀ Ψ, ∑ x, κ' Ψ x = 1) →
    (∑ ω : JointSampleOf (steaneTowers (fun k => cssState (V k)) fun _ => ℓ)
          (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
          (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) with
        ¬ TeleFrameGood H C fin τX τZ decS decS₁ Γ
          (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 +
              ∑ k, pairInjX (C.pl k) (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k),
            readFlip ω.1.1.toLeft ω.1.2.1.1.2)
          (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 +
              ∑ k, pairInjZ (C.pl k) (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k),
            readFlip ω.1.1.toLeft ω.1.2.1.2.2)
          (fun k => towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k +
            supportedRep (Sp k) (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k)
              (pairRegion (towerReg (fun k => cssState (V k)) (fun _ => ℓ) ω k))),
        jointWeight w κ' ω) ≤ ε

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The frame-level bound up to carried defects for chains of teleported gates** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, Section 5 and Sections 6–7, eqs. (28)–(29)). The statement of
`TeleFrameBound` with the graph-subspace hypothesis on `Sp k` replaced by zero syndromes of both
halves of its elements, the hypothesis on the zero-syndrome vectors dropped, and the good event
`TeleFrameGood` replaced by: every pair error differs from its representative by an element of
`Sp k`, and the run is correct up to carried defects (`TeleFrameGoodDefect`). -/
def TeleFrameDefectBound (H : Matrix κ ι F2) (S T B s K' ℓ Nt : ℕ) (p ε : ℝ) : Prop :=
  ∀ (C : TeleChain B T Nt) (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
  ∀ (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T)),
    (∀ l, #(effX l) ≤ s) → (∀ l, #(effZ l) ≤ s) →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') →
  ∀ (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2),
    (∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H) →
  ∀ (V : Fin Nt → LinearCode F2 (Qb κ ι ⊕ Qb κ ι))
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)),
    (∀ k, ∀ v ∈ Sp k, hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0) →
    (∀ k, ∀ v : Symp (cssState (V k)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (cssState (V k)).out ((cssState (V k)).circ.frag.outFrame v 0)) ∈
        Sp k) →
  ∀ (w : Finset (JointLoc (steaneTowers (fun k => cssState (V k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ), IsLocalStochastic w (fun _ => p) →
  ∀ (κ' : Finset (JointLoc (steaneTowers (fun k => cssState (V k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (steaneTowers (fun k => cssState (V k)) fun _ => ℓ) → ℝ),
    (∀ Ψ x, 0 ≤ κ' Ψ x) → (∀ Ψ, ∑ x, κ' Ψ x = 1) →
    (∑ ω : JointSampleOf (steaneTowers (fun k => cssState (V k)) fun _ => ℓ)
          (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
          (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) with
        ¬ ((∀ k, towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k +
            supportedRep (Sp k) (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k)
              (pairRegion (towerReg (fun k => cssState (V k)) (fun _ => ℓ) ω k)) ∈ Sp k) ∧
          TeleFrameGoodDefect H C fin τX τZ decS decS₁ Γ
            (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 +
                ∑ k, pairInjX (C.pl k) (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k),
              readFlip ω.1.1.toLeft ω.1.2.1.1.2)
            (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 +
                ∑ k, pairInjZ (C.pl k) (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k),
              readFlip ω.1.1.toLeft ω.1.2.1.2.2)
            (fun k => towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k +
              supportedRep (Sp k) (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k)
                (pairRegion (towerReg (fun k => cssState (V k)) (fun _ => ℓ) ω k))) 0),
        jointWeight w κ' ω) ≤ ε

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The failure bound gives the frame-level bound up to carried defects**: outside the event
bounded by `TeleTowerBound.teleChain`, the pair errors differ from their representatives by
elements of `Sp k` (`add_supportedRep_mem`) and the run is correct up to carried defects
(`teleChain_frame_defect_of_not_fail`). -/
theorem TeleTowerBound.teleFrameDefectBound {H : Matrix κ ι F2} {S T B s K' Vd ℓ Nt : ℕ}
    {p ε : ℝ} (h : TeleTowerBound H S T B s K' Vd ℓ Nt p ε) (hVd : 1 ≤ Vd) :
    TeleFrameDefectBound H S T B s K' ℓ Nt p ε := by
  intro C fin τX τZ decS hdecS decS₁ hdecS₁ Λ _ _ effX effZ hsX hsZ hKX hKZ Γ hΓS V Sp hSp h0
    w hw κ' hκ0 hκ1
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => jointWeight_nonneg hw hκ0 ω)
    (h.teleChain hVd C fin τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ V Sp h0 w hw
      κ' hκ0 hκ1)
  intro ω hω
  rw [mem_filter] at hω ⊢
  refine ⟨mem_univ _, ?_⟩
  by_contra hc
  obtain ⟨ht, hf⟩ := not_or.1 hc
  have hmem := fun k => add_supportedRep_mem (not_exists_not.1 ht k)
  exact hω.2 ⟨hmem, teleChain_frame_defect_of_not_fail H C fin τX τZ decS decS₁ Γ hΓS Sp hSp _ _ _
    _ (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω)
    (fun k => supportedRep (Sp k) (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k)
      (pairRegion (towerReg (fun k => cssState (V k)) (fun _ => ℓ) ω k))) hmem hf⟩

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The frame-level bound up to carried defects gives the frame-level bound**: for pair
subspaces in the graph subspaces of corrections preserving the zero-syndrome vectors, both halves
of every element have zero syndrome, and on the good event of `TeleFrameDefectBound` the defects
are stabilizers, so the run is correct at the level of Pauli frames
(`TeleFrameGoodDefect.teleFrameGood`). -/
theorem TeleFrameDefectBound.teleFrameBound {H : Matrix κ ι F2} {S T B s K' ℓ Nt : ℕ} {p ε : ℝ}
    (h : TeleFrameDefectBound H S T B s K' ℓ Nt p ε) : TeleFrameBound H S T B s K' ℓ Nt p ε := by
  intro C fin τX τZ decS hdecS decS₁ hdecS₁ Λ _ _ effX effZ hsX hsZ hKX hKZ Γ hΓS hΓK V Sp hSp h0
    w hw κ' hκ0 hκ1
  have hSp' : ∀ k, ∀ v ∈ Sp k,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 := fun k v hv => by
    have hg := hSp k hv
    refine ⟨hg.1, ?_⟩
    have e : sndBlock v = (sndBlock v + Γ k (fstBlock v)) + Γ k (fstBlock v) := by
      rw [add_assoc, f2_add_self, add_zero]
    rw [e, mulVec_add, hgpSympCheck_mulVec_of_mem H hg.2, hΓK k _ hg.1, add_zero]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => jointWeight_nonneg hw hκ0 ω)
    (h C fin τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ Γ hΓS V Sp hSp' h0 w hw κ'
      hκ0 hκ1)
  intro ω hω
  rw [mem_filter] at hω ⊢
  refine ⟨mem_univ _, fun ⟨hmem, hgood⟩ => hω.2 (hgood.teleFrameGood hΓS fun k => ?_)⟩
  rw [add_comm]
  exact (hSp k (hmem k)).2

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotCirc HGPSSF FTQCLean ExtractionSchedule SingleShotSpace
open FTQCLean.Tower (cssState towerLevel)
open FTQCLean.Tower.Steane (steaneUnenc)

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Chains of teleported gates are correct at the level of Pauli frames, with space overhead
`η / R` for every `η > 1`** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Sections 6–7,
eqs. (28)–(29), (34) and (39); the code family in the single-shot form of
Fawzi–Grospellier–Leverrier `arXiv:1808.03821`, Theorem 1 and Lemma 5). The statement of
`staggered_overhead_tower_noise` with its last conclusion replaced: every chain of teleported
gates of `T ≤ A W^β` rounds with at most `W ^ βt` steps, whose ancilla pairs are placed by the
chain, is correct at the level of Pauli frames except with probability at most `ε`
(`TeleFrameBound`).

**Scope restriction (sequential steps; graph-subspace pairs; representative modulo `Sp`; tower
level in `W`):** see the module docstring and `docs/paper-gaps/gottesman_unencoding.tex`. -/
theorem staggered_overhead_tele_frame (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η)
    (βt Vd : ℕ) (hVd : 2 ≤ Vd) :
    ∃ (s : ℕ) (hs : 0 < s),
      (∀ S₀ sc K' : ℕ, 0 < injSteaneThreshold (pcompGate D 2 2 (s * S₀) sc (K' + 1)) Vd) ∧
      ∀ (S₀ sc K' : ℕ) {p A β ε : ℝ}, 0 < S₀ → 1 ≤ sc → 0 ≤ p →
        p ≤ injSteaneThreshold (pcompGate D 2 2 (s * S₀) sc (K' + 1)) Vd → 0 ≤ A → 0 < ε →
      ∃ K₀ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧
        (∀ (Dh T D' : ℕ) {ιT : Type} [Fintype ιT]
          (V : ιT → LinearCode F2 (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m)))
          (τT : ∀ k, Timeline (steaneUnenc.lev (cssState (V k)) (towerLevel βt W)).circ.Q)
          {a b : ιT → ℕ},
          (∀ k q, a k ≤ (τT k).birth q ∧ (τT k).death q ≤ b k) →
          (Pairwise fun k l => b k < a l ∨ b l < a k) →
          (((protocolTimeline (Fin B × Qb (κ m) (ι m)) ((κ m × ι m) ⊕ (ι m × κ m)) Dh T S₀ s
              (modSlot hs B) τT).width D' : ℕ) : ℝ) ≤ η / R * W) ∧
        ∀ T : ℕ, (T : ℝ) ≤ A * (W : ℝ) ^ β → ∀ Nt : ℕ, Nt ≤ W ^ βt →
          TeleFrameBound (F.H m) (s * S₀) T B sc K' (towerLevel βt W) Nt p ε := by
  obtain ⟨s, hs, hpos, hmain⟩ := F.staggered_overhead_tower_noise hη βt Vd hVd
  refine ⟨s, hs, hpos, fun S₀ sc K' p A β ε hS₀ hsc hp0 hp hA hε => ?_⟩
  obtain ⟨K₀, W₀, hW⟩ := hmain S₀ sc K' hS₀ hsc hp0 hp hA hε
  refine ⟨K₀, W₀, fun W hW' => ?_⟩
  obtain ⟨m, B, h1, h2, h3, h4⟩ := hW W hW'
  exact ⟨m, B, h1, h2, h3, fun T hT Nt hNt =>
    ((h4 T hT Nt hNt).teleFrameDefectBound (by omega)).teleFrameBound⟩

end SingleShotCSSFamily
